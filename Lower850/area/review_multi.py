"""Small exact polynomial and boundary comparison for the multi-insertion DLLs."""

from hashlib import sha256
from fractions import Fraction as F
from functools import lru_cache
from itertools import chain, product
import json
from pathlib import Path
import struct
import sys
from time import perf_counter


sys.path.insert(0, str(Path(__file__).resolve().parent))
from review_engine import Q, coeff, det, extrema, independent, indices, v, witness
from augment import Extended, longer
from trace import polies, readweak
from wide import ReplayMany


SCALE = 1024
MAX_FACTOR = 4096 * SCALE


def require(test, label):
    if not test:
        raise ValueError(label)


def encode(columns):
    payload = bytearray((len(columns),))
    for weight, runs, inserts in columns:
        payload.extend(struct.pack("<IBB", weight, len(runs), len(inserts)))
        for slot, start, stop in runs:
            payload.extend(struct.pack("<HH", 2048 * slot + start, stop))
        for bridge, sample in inserts:
            payload.extend(struct.pack("<BH", bridge, sample))
    return bytes(payload)


def exact_coefficients(x, z):
    return [[det(a, b) for b in z] for a in x]


def least_signed(numbers):
    terms = [[n // Q for n in row] for row in numbers]
    return terms[0][0] - sum(abs(n) for j, row in enumerate(terms) for k,n in enumerate(row)
                            if j or k) - 256


def strict_coefficients(x, y, z):
    matrices = [exact_coefficients(a, b) for a, b in ((x, y), (y, z), (x, z))]
    f, g, width = map(least_signed, matrices)
    require(width > 0, "positive interval bridge width")
    kz = 0 if f > 0 else 1 + (-f * SCALE) // width
    kx = 0 if g > 0 else 1 + (-g * SCALE) // width
    require(SCALE * f + kz * width > 0 and SCALE * g + kx * width > 0,
            "substituted sector strict on both sides")
    return matrices, kx, kz, SCALE + kx + kz


def oracle(points, bonuses, poses, columns):
    polynomial = {(): 0}
    bases = {}
    factors = []

    def add(key, value):
        polynomial[key] = polynomial.get(key, 0) + value

    for weight, runs, inserts in columns:
        case = tuple(runs)
        if case not in bases:
            bases[case], _, _, _ = independent(points, bonuses, poses, witness([(1, runs)]))
        for key, value in bases[case].items():
            add(key, weight * value)
        add((), weight * 300)
        for edge, point in inserts:
            a, _, i = runs[edge]
            b, j, _ = runs[(edge+1) % len(runs)]
            x = coeff(points, poses, a, i)
            y = coeff(points, poses, 6, point)
            z = coeff(points, poses, b, j)
            matrices, kx, kz, factor = strict_coefficients(x, y, z)
            factors.append((edge, point, kx, kz, factor))
            if factor > MAX_FACTOR:
                return None, factors
            for matrix, (sa, sb, sign) in zip(matrices, ((a, 6, 1), (6, b, 1), (a, b, -1))):
                for i, row in enumerate(matrix):
                    for j, exact in enumerate(row):
                        slots = ((sa, i), (sb, j))
                        key = tuple(sorted(indices(slot, k) for slot, k in slots if k))
                        require(len(key) < 2 or key[0] != key[1], "separate-affine polynomial")
                        numerator = (exact // Q) * SCALE
                        value = (-1 if numerator < 0 else 1) * (abs(numerator) // factor)
                        add(key, weight * sign * value)
            add((), -1024 * weight)
    total = sum(column[0] for column in columns)
    divisor = 1 << (total - 1).bit_length()
    polynomial = {key: value // divisor for key, value in polynomial.items() if value}
    polynomial[()] -= 406
    active = sorted(set(chain.from_iterable(polynomial)))
    require(len(active) <= 8, "small exact sign enumeration")
    coins = product((-1, 1), repeat=len(active))
    smallest = extrema(polynomial, (dict(zip(active, c)) for c in coins))
    return max(0, smallest) * divisor // total, factors


def load(engine, points, bonuses):
    for i, p in enumerate(points):
        require(engine.lib.put(i, len(p), (v.I * (2 * len(p)))(*chain.from_iterable(p)),
                               (v.I * len(p))(*bonuses[i])) == 1, ("put", i))
        engine.v[8*i+4] = Q


def true_fan(points, poses, chosen, reference, orientation):
    _, runs, inserts = chosen
    _, factors = oracle(points, [[0]*len(p) for p in points], poses, [chosen])
    position = {i:(j,kx,kz,r) for i,j,kx,kz,r in factors}

    @lru_cache(maxsize=None)
    def point(slot, vertex):
        x,y,h,k,c,s,d,e = poses[8*slot:8*slot+8]
        require(c==Q and s==0,"identity center for geometric sample")
        t = F(orientation,50000) if d and e else F(0)
        co,si = (1-t*t)/(1+t*t),2*t/(1+t*t)
        xx,yy = F(x+orientation*h,Q),F(y-orientation*k,Q)
        a,b = points[slot][vertex]
        exact = xx+(co*a-si*b)/Q,yy+(co*b+si*a)/Q
        X = 1+(co-1)*Q/d if d else 0
        Y = si*Q/e if e else 0
        require(-1<=X<=1 and -1<=Y<=1,"sample angle within affine box")
        values = (1,orientation,-orientation,X,Y)
        fixed = coeff(points,poses,slot,vertex)
        for dimension in range(2):
            pseudo = sum(w*p[dimension] for w,p in zip(values,fixed))
            require(abs(pseudo-Q*exact[dimension])<7,"sample coordinate rounding")
        return exact

    original, expanded, correction = [], [], F(0)
    for edge,(slot,start,stop) in enumerate(runs):
        count = len(points[slot])
        segment = [point(slot,(start+i)%count) for i in range((stop-start)%count+1)]
        original.extend(segment)
        expanded.extend(segment)
        if edge in position:
            j,kx,kz,r = position[edge]
            next_slot,next_start,_ = runs[(edge+1)%len(runs)]
            x,y,z = segment[-1],point(6,j),point(next_slot,next_start)
            inserted = tuple((kx*a+SCALE*b+kz*c)/r for a,b,c in zip(x,y,z))
            require(det(x,inserted)>0 and det(inserted,z)>0,"true sample interior insertion")
            expanded.append(inserted)
            correction += F(SCALE,r)*(det(x,y)+det(y,z)-det(x,z))

    def verify(points):
        edges = list(zip(points,points[1:]+points[:1]))
        require(all(det(a,b)>0 for a,b in edges),"true sample order")
        signs = [(p[1]<0 or p[1]==0 and p[0]<0) for p in points]
        require(sum(a and not b for a,b in zip(signs,signs[1:]+signs[:1]))==1,"true sample one wrap")
        return sum(det(a,b) for a,b in edges)

    old,new = verify(original),verify(expanded)
    require(new-old==correction and Q*new>=reference,"true sample exact area change")
    return len(expanded)


def authentic_frontier():
    replay = ReplayMany(838301)
    leaf, _, _, box, source = next(readweak(Path("traces"), 0))
    original = list(polies(source))
    catalog = v.bodies()
    replay.big.bind(replay.table[0])
    results = []
    for selected in (4,5,4):
        replay.big.more(selected)
        replay.big.update(longer(box))
        points = [catalog[j][0] for j in (*replay.big.sel,selected)]
        sample = len(points[6])//4
        seventh = coeff(points,replay.big.v,6,sample)
        trial = None
        for _,runs in original:
            insertions = []
            for i, ((a, _, j), (b, k, _)) in enumerate(zip(runs, runs[1:]+runs[:1])):
                x,z = coeff(points,replay.big.v,a,j),coeff(points,replay.big.v,b,k)
                if least_signed(exact_coefficients(x,z))<=0:
                    continue
                _,_,_,factor = strict_coefficients(x,seventh,z)
                if factor<=MAX_FACTOR:
                    insertions.append((i,sample))
            if len(insertions)>=2:
                trial = 1,runs,insertions[:2]
                break
        require(trial is not None,"two feasible bridges in authentic record")
        amplification = (2**32-1)//max(w for w,_ in original)
        columns = [(w*amplification,runs,[]) for w,runs in original]+[trial]
        data = encode(columns)
        old_count = replay.counts['simultaneous']
        replay.sub(['T', selected, ['B', data.hex()]], box, source, 0, leaf)
        require(replay.counts['simultaneous']==old_count+1,"authentic B count")
        bound = replay.big.out[0]
        results.append((0,leaf,selected,bound,trial[2]))
    require(results[0]==results[2],"authentic T slot refreshed deterministically")

    rejected = []
    for label,tree,shape in (
        ("B outside T",['B',data.hex()],box),
        ("nested T",['T',4,['T',4,['B',data.hex()]]],box),
        ("bad T catalog index",['T',len(catalog),['B',data.hex()]],box),
        ("malformed B after T",['T',4,['B',(data+b'\0').hex()]],box),
    ):
        try:
            replay.sub(tree,shape,source,0,leaf)
        except ValueError:
            rejected.append(label)
        else:
            raise ValueError(("authentic replay rejection",label))
    return results,rejected


def main():
    stamp = perf_counter()
    disk = v.bodies()[0][0]
    smaller = [(4*x//5, 4*y//5) for x,y in disk]
    points = [smaller]*6+[disk]
    bonuses = [[0]*len(p) for p in points]
    engines = [Extended("multi")]
    for engine in engines:
        load(engine, points, bonuses)
        engine.v[18:20] = [Q//7000, Q//9000]
        engine.v[22:24] = [Q//30000, Q//10000]
        engine.v[50:52] = [Q//5000, Q//8000]
        engine.v[54:56] = [Q//20000, Q//8000]
    runs = [(0, 0, 500), (2, 553, 1495)]
    distant = [(0, 0, 400), (2, 460, 960), (3, 1005, 1485)]
    many = [(i % 2 * 2, 24*i, 24*i+14) for i in range(64)]
    cases = [
        ("base only", [(1, runs, [])]),
        ("neighboring and wrap bridges", [(1, runs, [(0, 515), (1, 1515)])]),
        ("same seventh sample in both sectors", [(1, runs, [(0, 460), (1, 460)])]),
        ("fractional sector weights", [(1, distant, [(0, 390), (1, 1020), (2, 1500)])]),
        ("signed largest column weight", [(2**32-1, runs, [(0, 460), (1, 10)]),
                                          (8191, distant, [(1, 980)]), (1, runs, [])]),
        ("maximum total weight", [(2**32-1, runs, [(0, 515), (1, 1515)])]*96),
        ("all 64 bridges", [(1, many, [(i, 24*i+19) for i in range(64)])]),
        ("maximum length and weight", [(2**32-1, many, [(i, 24*i+19) for i in range(64)])]*96),
    ]
    results = []
    geometric = []
    for label, columns in cases:
        expected, factors = oracle(points, bonuses, engines[0].v, columns)
        require(expected is not None, (label, factors))
        data = encode(columns)
        for engine in engines:
            code = engine.lib.augmented(data, len(data), engine.v, 3*Q, engine.out)
            require(code == 1 and engine.out[0] == expected, (label, code, engine.out[0], expected))
            for early_goal in (0,expected):
                code = engine.lib.augmented(data,len(data),engine.v,early_goal,engine.out)
                require(code==1 and 0<=engine.out[0]<=expected,(label,"early cutoff",early_goal))
        results.append({"case":label, "bound":expected, "insertions":len(factors),
                        "wire_bytes":len(data),
                        "factor_min":min((f[-1] for f in factors),default=None),
                        "factor_max":max((f[-1] for f in factors),default=None)})
        if label in ("neighboring and wrap bridges","same seventh sample in both sectors",
                     "fractional sector weights"):
            for phase in (-1,0,1):
                geometric.append((label,phase,true_fan(points,engines[0].v,columns[0],expected,phase)))

    invalid = [
        ("duplicate bridge", encode([(1,runs,[(0,500),(0,515)])])),
        ("descending bridge", encode([(1,runs,[(1,1515),(0,515)])])),
        ("bridge outside column", encode([(1,runs,[(2,515)])])),
        ("sample outside seventh body", encode([(1,runs,[(0,1536)])])),
        ("seventh body in base", encode([(1,[(6,0,500),runs[1]],[])])),
        ("zero column weight", encode([(0,runs,[])])),
        ("truncated record", encode([(1,runs,[(0,515)])])[:-1]),
        ("trailing byte", encode([(1,runs,[])])+b"\0"),
        ("empty", b""),
        ("too many columns", bytes((97,))),
        ("too many bytes", b"\1"+bytes(45000)),
    ]
    for label,data in invalid:
        for engine in engines:
            require(engine.lib.augmented(data,len(data),engine.v,3*Q,engine.out)<0, label)

    cap_runs = [(0,0,500),(2,501,1495)]
    x,y = smaller[500]
    z,t = smaller[501]
    for engine in engines:
        engine.v[16:24] = [x-z-y//10**6,y-t+x//10**6,0,0,Q,0,0,0]
        engine.v[48:56] = [0,0,0,0,Q,0,0,0]
        base = encode([(1,cap_runs,[])])
        require(engine.lib.augmented(base,len(base),engine.v,3*Q,engine.out)==1,
                "capped example's base valid")
        bad = encode([(1,cap_runs,[(0,1280)])])
        want,factors = oracle(points,bonuses,engine.v,[(1,cap_runs,[(0,1280)])])
        require(want is None and factors[0][-1]>MAX_FACTOR,"fractional multiplier exceeds cap")
        require(engine.lib.augmented(bad,len(bad),engine.v,3*Q,engine.out)==0,
                "base valid, insertion rejected after cap")

    authentic, rejected = authentic_frontier()
    paths = ("engine.c", "core7.h", "addcore.py", "extra.c", "multi.c", ("multi.dll" if sys.platform=="win32" else "multi.so"),
             "augment.py", "wide.py", "traces/block-00.json")
    print(json.dumps({"files":{p:sha256(Path(p).read_bytes()).hexdigest() for p in paths},
                      "exact_bounds":results,"malformed":[label for label,_ in invalid],
                      "geometric_checks":geometric,
                      "actual_pass2_leaf_B":authentic,"B_T_rejections":rejected,
                      "rejected_fractional_cap_raw":factors[0][-1],
                      "seconds":round(perf_counter()-stamp,3)},indent=2))


if __name__ == "__main__":
    main()
