"""Independent geometry and root checks, reading only the H8C header and footer."""

from fractions import Fraction as F
from math import factorial, isqrt
from pathlib import Path
import json
import struct
import sys
from time import perf_counter


ROOT = Path(__file__).resolve().parent.parent
LOWER = ROOT/'lower'
Q = 1 << 55
ROOT_BOX = ((F(-1, 64), F(65, 64)),)*2 + ((F(0), F(1)),)*6


def require(test, case):
    if not test:
        raise ValueError(case)


def file_metadata(path):
    entry = struct.Struct('<HH'+'bbBI'*8+'QQ')
    with path.open('rb') as source:
        require(source.read(8) == b'H8CERT1\n', 'magic')
        length, = struct.unpack('<I', source.read(4))
        require(0 < length <= 5000, 'metadata length')
        meta = json.loads(source.read(length))
        values = ('H8C-1', 128, 72050, 838300, 12, 55)
        keys = ('format', 'ext1', 'rho1', 'target', 'roots', 'blocks')
        require(tuple(meta[k] for k in keys) == values, 'metadata')
        roots, trial_pairs, payload = [], [], 0
        for _ in range(meta['blocks']):
            a, b, *data = entry.unpack(source.read(entry.size))
            require(a != b and 0 <= a < len(meta['bodies']) and 0 <= b < len(meta['bodies']), 'trial pair')
            trial_pairs.append((a, b))
            box = []
            for i in range(8):
                l, r, p, k = data[4*i:4*i+4]
                require(-16 <= l < r <= 48 and 0 <= p <= 32 and 0 <= k < 1 << p, 'root coordinate encoding')
                box.append((F(l, 32)+F((r-l)*k, 32 << p),
                            F(l, 32)+F((r-l)*(k+1), 32 << p)))
            packed, unpacked = data[-2:]
            require(0 < packed < 1 << 28 and 0 < unpacked < 1 << 30, 'payload lengths')
            payload += packed
            roots.append(tuple(box))
        source.seek(payload, 1)
        require(source.read(8) == b'H8CFIN1\n' and not source.read(1), 'footer or size')
    return meta, roots, trial_pairs


def meet(left, right):
    hit = tuple((max(a, c), min(b, d)) for (a,b),(c,d) in zip(left,right))
    return hit if all(a < b for a,b in hit) else None


def subtract(box, cut):
    hit = meet(box, cut)
    if hit is None:
        return [box]
    remaining = []
    for i, ((a,b),(c,d)) in enumerate(zip(box,hit)):
        if a < c:
            remaining.append(hit[:i]+((a,c),)+box[i+1:])
        if d < b:
            remaining.append(hit[:i]+((d,b),)+box[i+1:])
    return remaining


def cover(roots):
    residual = [ROOT_BOX]
    for box in roots:
        residual = [piece for old in residual for piece in subtract(old,box)]
    return residual


def root_check(roots):
    for box in roots:
        require(meet(box, ROOT_BOX) == box, 'outside common domain')
    first = roots[:12]
    require(all(meet(first[i],first[j]) is None for i in range(12) for j in range(i)), 'root overlap')
    require(not cover(first), 'common domain hole')
    (lo,hi), *rest = first[0]
    bad = [((lo,hi-F(1,1 << 44)), *rest), *first[1:]]
    require(bool(cover(bad)), 'negative test: shrunken root accepted')
    require(F(7,100)*(2*ROOT_BOX[0][1]-1) > F(1441,20000), 'triangle displacement domain')


def atan_interval(q):
    count = 32
    total = sum((F((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(count)), F(0))
    return total, total+F(1,(2*count+1)*q**(2*count+1))


def pi_interval():
    x,y = atan_interval(5)
    a,b = atan_interval(239)
    return 16*x-4*b, 16*y-4*a


def unit(turn, pi):
    turn = (turn+1)%2-1
    x = turn*sum(pi)/2
    re, im, term = F(1), F(0), F(1)
    for n in range(1,51):
        term *= x/n
        if n % 2:
            im += (-1)**((n-1)//2)*term
        else:
            re += (-1)**(n//2)*term
    tail = abs(turn)*(pi[1]-pi[0])/2+abs(x)**51/factorial(51)
    return (re-tail,re+tail), (im-tail,im+tail)


def interval_div(a,b):
    require(b[0] > 0, 'divider')
    endpoints = [x/y for x in a for y in b]
    return min(endpoints),max(endpoints)


def ceil(x):
    return -((-x)//1)


def regular_centers(n, pi):
    denom = tuple(2*x for x in unit(F(1,2*n),pi)[0])
    scale = 512*Q
    result = []
    for i in range(n):
        parts = (interval_div(v,denom) for v in unit(F(2*i,n),pi))
        result.append(tuple((scale*x//1,ceil(scale*y)) for x,y in parts))
    return result


def cross(p,q):
    return p[0]*q[1]-p[1]*q[0]


def squared(p):
    return p[0]**2+p[1]**2


def ordered_turns(points):
    turns = 0
    for p,q in zip(points,points[1:]+points[:1]):
        require(cross(p,q) > 0, 'non-positive adjacent wedge')
        turns += (p[1],p[0]) < (0,0) <= (q[1],q[0])
    return turns


def sample_checks(metadata, pi):
    # Reuse only the untrusted coordinate generators, with independent predicates.
    sys.path.insert(0,str(LOWER))
    from bodies import regular, five, odd

    trials = [(f'R{n}', regular(n), n, r, p)
              for n,r,p in [(0,499,0),(3,422,7),(5,474,15),(7,487,10),(9,492,9),(11,494,9)]]
    for j,spec in enumerate(metadata['bodies'],4):
        fam = spec['fam']
        n = spec.get('n', 5)
        if j<6:
            require(fam=='R' and n==2*j+1 and (spec['div'],spec['lim'])==(n,9),'regular slot')
            continue
        require(fam in ('P','H') and (spec['div'],spec['lim'])==(1,20),'nonregular slot')
        points = five(spec['c']) if fam == 'P' else odd(n,spec['ang'])
        trials.append((f'{fam}{n} #{j}',points,None,460,20))

    square = [(1,0),(0,1),(-1,0),(0,-1)]
    require(ordered_turns(square) == 1 and ordered_turns(square+square) == 2, 'negative double winding test')
    checks = []
    from bodies import bodies
    from contextlib import chdir
    with chdir(LOWER):frames=bodies()
    require(len(trials)==len(frames)==24,'trial count')
    require(sum(len(q[1])for q in trials)==11200,'point count')
    for serial,(name,points,n,r,lim) in enumerate(trials):
        coords,bonus,spec=frames[serial]
        require(list(coords)==list(points) and len(bonus)==len(points),'coordinates')
        require(spec['lim']==lim and spec['div']==([0,0,30,7,9,11][serial] if serial<6 else 1),'physical scaling')
        require(ordered_turns(points) == 1, ('winding',name))
        require(all(2500*squared(p) < 29**2*Q*Q for p in points), ('outer radius',name))
        edges = list(zip(points,points[1:]+points[:1]))
        for (p,q),g in zip(edges,bonus,strict=True):
            l2 = squared((p[0]-q[0],p[1]-q[1]))
            require(g>=0 and ((3 if serial==0 else 6)*Q**2*g)**2<=l2**3,'arc bonus')
            require(l2*10**8 > Q*Q and 1600*l2 < Q*Q, ('chord length',name))
            require(10**6*cross(p,q)**2 > r*r*Q*Q*l2, ('inner radius',name))
        if n == 0:
            require(all(4*squared(p) <= Q*Q for p in points), 'disk point')
        elif n is None:
            require({(-x,y) for x,y in points} == set(points), ('y mirror',name))
            for i, (x,y) in enumerate(points):
                require(all((x-a)**2+(y-b)**2 <= Q*Q for a,b in points[:i]), ('diameter',name,i))
        else:
            for (a,b),(c,d) in regular_centers(n,pi):
                for x,y in points:
                    dx = max(abs(512*x-a),abs(512*x-b))
                    dy = max(abs(512*y-c),abs(512*y-d))
                    require(dx*dx+dy*dy <= (512*Q)**2, ('regular circle',name))
        checks.append({'trial':name, 'points':len(points), 'inradius_thousandths':r, 'translation_percent':lim})
    return checks


def cutoff_check(pi):
    r3 = json.loads((ROOT/'frame'/'cutoff_exact.json').read_bytes())
    rho, error = F(r3['rho']), F(r3['rounding_budget'])
    shift = rho*pi[1]/(6*(r3['directions']-1))
    factor = 1+2*error
    k2 = (F(r3['minimum_fan_area'])-factor*F(13,10)*shift)/factor**2
    require(rho == F(1441,20000) and k2 > F('0.839020356278827'), 'R3 transfer')
    rest = min(F('3.1415')*r*r+2*r*l for r,l in [(F('.474'),F('.15')), (F('.487'),F('.10')),
                (F('.492'),F('.09')), (F('.494'),F('.09')), (F('.460'),F('.20'))])
    require(rest > k2, 'cutoff ordering')
    factors = [F((2*Q*level)//10**6+1, 2*Q) for level in (838350,838400,838500,838600,839000,839020)]
    require(all(x < k2 for x in factors), 'certified grid threshold against cutoff')
    require(F((2*Q*839021)//10**6+1,2*Q) > k2, 'negative cutoff test')

    require(2*F('.201')**2 < F('.285')**2, 'norm of displacement')
    chordline = F('.422')-F('.285')
    angle = F(1,40)
    require(F('.999')**2+angle**2 < 1, 'arc angle cosine')
    radial = chordline*F('.999')-F('.865')*angle-angle
    eps = F(5,Q)
    ray_error = 2*F('.865')*eps+eps**2
    require(radial > F('.09') and ray_error < F(10,Q)
            and ray_error < chordline*F('.0001'), 'arc and winding margins')
    return {'R3_floor_1e15':k2*10**15//1, 'other_cutoff_minimum':str(rest),
            'arc_radial_margin':str(radial), 'grid_cutoffs_checked':len(factors)}


def circle(q):
    return (1-q*q)/(1+q*q), 2*q/(1+q*q)


def fan_twice(points):
    def chain(order):
        out = []
        for p in order:
            while len(out) >= 2:
                a,b = out[-2:]
                if cross((b[0]-a[0],b[1]-a[1]),(p[0]-a[0],p[1]-a[1])) > 0:
                    break
                out.pop()
            out.append(p)
        return out

    order = sorted(set(points))
    hull = chain(order)[:-1]+chain(reversed(order))[:-1]
    require(ordered_turns(hull) == 1, 'cutoff sample hull')
    return sum(cross(p,q) for p,q in zip(hull,hull[1:]+hull[:1]))


def independent_cutoff_samples():
    # Use a rational half-angle grid instead of the original equal-angle recurrence.
    scale = 1 << 64
    rho = F(1441,20000)
    error = F(1,1 << 44)
    require(F(16,scale) < error, 'sample rounding allowance')
    disk, triangle = [(0,0)], []
    for k in range(48):
        x,y = circle(F(k,48))
        for _ in range(4):
            disk.append((scale*x//2,scale*y//2))
            x,y = -y,x
    r = F(isqrt(scale*scale//3),scale)
    sine120 = F(isqrt(3*scale*scale),2*scale)
    require(12*F('.27')**2 > (1-F('.27')**2)**2, 'first arc starts after 30 degrees')
    for k in range(49):
        x,y = circle(F('.27')+F('.73')*k/48)
        x,y = x-r/2,y-F(1,2)
        for _ in range(3):
            triangle.append((scale*x//1,scale*y//1))
            x,y = -x/2-sine120*y, sine120*x-y/2

    size = 256
    require(3*F('.58')**2 > 1, 'outer angle sample covers sixty degrees')
    best = None
    for j in range(size+1):
        x,y = circle(F('.58')*j/size)
        tx,ty = scale*rho*x//1,scale*rho*y//1
        area = fan_twice(disk+[(a+tx,b+ty) for a,b in triangle])
        if best is None or area < best:
            best = area
    delta = rho*F('.58')/size
    expansion = 1+2*error
    lower = (F(best,2*scale*scale)-expansion*F('1.3')*delta)/expansion**2
    require(lower > F('.8386'), 'independent cutoff floor')
    return {'independent_cutoff_floor_1e12':lower*10**12//1, 'cutoff_angle_samples':size+1}


def main():
    start = perf_counter()
    metadata, roots, pairs = file_metadata(LOWER/'dominio_838300.h8c')
    root_check(roots)
    pi = pi_interval()
    samples = sample_checks(metadata,pi)
    summary = {'status':'PASS', 'roots':len(roots), 'root_cover_count':12,
               'trial_pairs':len(set(pairs)), 'trial_samples':samples, **cutoff_check(pi),
               **independent_cutoff_samples(),
               'seconds':round(perf_counter()-start,3)}
    print(json.dumps(summary,indent=2))


if __name__ == '__main__':
    main()
