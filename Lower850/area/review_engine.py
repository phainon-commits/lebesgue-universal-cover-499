"""Small independent integer oracle for existing H8C engine.dll."""

from itertools import chain, islice, product
import json
from hashlib import sha256
import os
from pathlib import Path
from random import Random
import sys
from time import perf_counter


LOWER = Path(__file__).resolve().parents[1] / "lower"
os.chdir(LOWER)
sys.path.insert(0, str(LOWER))
import verify as v


Q = 1 << 55


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def difference(a, b):
    return a[0] - b[0], a[1] - b[1]


def dfix(a, b):
    return det(a, b) // Q


def var_ids(slot):
    return range(1, 0 if not slot else 3 if slot == 1 else 5)


def indices(slot, local):
    return 4 * slot + local - 1


def coeff(points, poses, slot, vertex):
    x, y, h, k, c, s, d, e = poses[8 * slot:8 * slot + 8]
    a, b = points[slot][vertex]
    ar, br = (c * a - s * b) // Q, (c * b + s * a) // Q
    xc, yc = d * ar // Q, d * br // Q
    return ((x + ar - xc, y + br - yc), (h, 0), (0, k), (xc, yc), (-e * br // Q, e * ar // Q))


def parse(data):
    pos = 1
    for _ in range(data[0] - 32):
        count = data[pos]
        pos += 1
        weight = 1
        if data[0] != 33:
            weight = int.from_bytes(data[pos:pos + 4], "little")
            pos += 4
        runs = []
        for _ in range(count):
            slot, first = divmod(int.from_bytes(data[pos:pos + 2], "little"), 2048)
            last = int.from_bytes(data[pos + 2:pos + 4], "little")
            runs.append((slot, first, last))
            pos += 4
        yield weight, runs
    assert pos == len(data)


def independent(points, bonuses, poses, data):
    polynomial = {}
    weighted_bonus = 0
    total = 0

    def add(key, value):
        key = tuple(sorted(key))
        polynomial[key] = polynomial.get(key, 0) + value

    for weight, runs in parse(data):
        total += weight
        total_area = -256 * len(runs)
        for (slot, first, last), (following, next_first, _) in zip(runs, runs[1:] + runs[:1]):
            x = coeff(points, poses, slot, first)
            y = coeff(points, poses, slot, last)
            z = coeff(points, poses, following, next_first)
            n = len(points[slot])
            path = [(first + j) % n for j in range((last - first) % n)]
            for j in path:
                cap = bonuses[slot][j]
                weighted_bonus += weight * cap
                total_area += dfix(points[slot][j], points[slot][(j + 1) % n]) + cap
            if slot and first != last:
                center = tuple(poses[8 * slot:8 * slot + 2])
                trans = (center, x[1], x[2])
                delta = [difference(y[j], x[j]) for j in range(5)]
                for i in range(3):
                    for j in (0, 3, 4):
                        key = tuple(indices(slot, index) for index in (i, j) if index)
                        add(key, weight * dfix(trans[i], delta[j]))
            for i, j in product(chain((0,), var_ids(slot)), chain((0,), var_ids(following))):
                key = tuple(indices(side, index) for side, index in ((slot, i), (following, j)) if index)
                add(key, weight * dfix(y[i], z[j]))
        add((), weight * total_area)
    divisor = 1 << (total - 1).bit_length()
    normalized = {key: value // divisor for key, value in polynomial.items() if value}
    normalized[()] = normalized.get((), 0) - 300
    return normalized, divisor, total, weighted_bonus // total


def extrema(polynomial, assignments):
    return min(sum(coef * (s[key[0]] if key else 1) * (s[key[1]] if len(key) > 1 else 1)
                   for key, coef in polynomial.items()) for s in assignments)


def compare(engine, points, bonuses, data, rng, exact=False):
    polynomial, divisor, total, bonus = independent(points, bonuses, engine.v, data)
    active = sorted({index for key in polynomial for index in key})
    exact = exact or len(active) <= 8
    if exact:
        assignments = (dict(zip(active, s)) for s in product((-1, 1), repeat=len(active)))
    else:
        assignments = ({i: rng.choice((-1, 1)) for i in active} for _ in range(128))
    sampled = max(0, extrema(polynomial, assignments)) * divisor // total
    records = []
    for goal in (0, Q, 2 * Q * 838300 // 10**6 + 1, 3 * Q):
        ok = engine.f(data, len(data), engine.v, goal, engine.out)
        assert ok == 1, (ok, data.hex()[:100])
        returned, g = engine.out
        assert g == bonus and returned <= sampled, (returned, sampled, g, bonus)
        records.append(returned)
    if exact:
        assert records[-1] == sampled, (records, sampled)
    return {"sign_dimensions": len(active), "exact": exact,
            "bonus": bonus, "bounds": records, "oracle": sampled}


def witness(fans):
    payload = bytearray((len(fans) + 32,))
    for w, runs in fans:
        payload.append(len(runs))
        if len(fans) > 1:
            payload.extend(w.to_bytes(4, "little"))
        for slot, start, stop in runs:
            payload.extend((2048 * slot + start).to_bytes(2, "little"))
            payload.extend(stop.to_bytes(2, "little"))
    return bytes(payload)


def synthetic(engine, points, bonuses):
    disk, disk_bonus = points[0], bonuses[0]
    for which in (2, 3):
        check = engine.lib.put(which, len(disk),
                               (v.I * (2 * len(disk)))(*chain.from_iterable(disk)),
                               (v.I * len(disk))(*disk_bonus))
        assert check == 1
    engine.v[:] = [0] * 48
    for i in range(6):
        engine.v[8 * i + 4] = Q
    caps = [disk_bonus] * 6
    pts = [disk] * 6
    patterns = [
        witness([(1, [(2, 0, 501), (3, 512, 1000), (0, 1024, 1510)])]),
        witness([(2**32 - 1, [(2, 0, 501), (3, 512, 1000), (0, 1024, 1510)]),
                 (211, [(2, 0, 505), (3, 512, 1008), (0, 1024, 1530)])]),
    ]
    rng = Random(591237)
    rows = []
    for mode in ("zero", "errors", "signed centers"):
        if mode != "zero":
            for k, sign in ((2, -1), (3, 1)):
                engine.v[8*k+2:8*k+4] = [Q // 20000, Q // 30000]
                engine.v[8*k+6:8*k+8] = [Q // 50000, Q // 60000]
                if mode == "signed centers":
                    engine.v[8*k:8*k+2] = [sign * (Q // 40000), sign * (Q // 70000)]
        for data in patterns:
            rows.append({"mode": mode} | compare(engine, pts, caps, data, rng, exact=True))
    return rows


def main():
    start = perf_counter()
    _, table = v.read_table()
    regions = v.partition(table)
    engine = v.Engine()
    probe = getattr(engine.lib, "probe", None)
    check_rounding = []
    if probe is not None:
        probe.argtypes = [v.I, v.I]
        probe.restype = v.I
        check_rounding = [(-1, 1), (-Q - 7, 2), (Q + 7, -2), (-Q - 7, -2), (Q, -Q)]
        assert all(probe(a, b) == a * b // Q for a, b in check_rounding)
    bodies = v.bodies()
    minimum_edge_squared = min(sum(c*c for c in difference(a, b)) for p, _, _ in bodies
                               for a, b in zip(p, p[1:] + p[:1]))
    assert minimum_edge_squared * 10**12 > Q * Q
    rng = Random(519231)
    rows = []
    for block in (0, 4, 12, 27, 54):
        rec = table[block]
        engine.bind(rec)
        points, bonuses, _ = zip(*(bodies[i] for i in engine.sel))
        for box, data in islice(v.leaves(block, rec, regions, engine, [0] * 5), 2):
            engine.update(box)
            rows.append({"block": block} | compare(engine, points, bonuses, data, rng))
    result = {
        "hashes": {name: sha256(Path(name).read_bytes()).hexdigest() for name in ("engine.c", ("engine.dll" if os.name=="nt" else "engine.so"))},
        "probe_export_present": probe is not None,
        "signed_multiplication_checks": len(check_rounding),
        "sampled_leaves": rows,
        "synthetic": synthetic(engine, points, bonuses),
        "minimum_edge_squared_in_fixed_point_grid": minimum_edge_squared,
        "elapsed_seconds": perf_counter() - start,
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
