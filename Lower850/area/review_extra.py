"""Small exact integer cross-check of the seventh-body area kernel."""

import os,hashlib
from itertools import chain, product
import json
from pathlib import Path
import struct

from review_engine import Q, coeff, dfix, extrema, independent, indices, v
from augment import Extended, longer


def require(condition, label):
    if not condition:
        raise ValueError(label)


def bound(a, b):
    return dfix(a[0], b[0]) - 256 - sum(
        abs(dfix(x, y)) for i, x in enumerate(a) for j, y in enumerate(b) if i or j
    )


def divide(a, b):
    return a // b if a >= 0 else -((-a) // b)


def encode(runs, columns):
    data = b"".join(struct.pack("<HH", 2048 * side + start, stop) for side, start, stop in runs)
    new = bytes((len(columns),))
    standard = bytes((32 + len(columns),))
    for weight, edge, point in columns:
        new += struct.pack("<IBBH", weight, len(runs), edge, point) + data
        if len(columns) > 1:
            standard += struct.pack("<BI", len(runs), weight) + data
        else:
            standard += bytes((len(runs),)) + data
    return new, standard


def oracle(pts, bonus, poses, columns, runs):
    # Reconstruct the unnormalized base polynomial using divisor 1, then
    # apply the multi-column weight sum and the additional signed bridges.
    solo = encode(runs, [(1, 255, 0)])[1]
    base_coeff, _, _, _ = independent(pts, bonus, poses, solo)
    base_coeff[()] += 300
    total = sum(w for w, _, _ in columns)
    polynomial = {k: w * total for k, w in base_coeff.items()}
    factors = []

    def add(a, sa, b, sb, w, r):
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                key = tuple(sorted(indices(s, k) for s, k in ((sa, i), (sb, j)) if k))
                polynomial[key] = polynomial.get(key, 0) + w * divide(dfix(x, y), r)

    for w, e, j in columns:
        if e == 255:
            continue
        sa, _, a = runs[e]
        sb, b, _ = runs[(e + 1) % len(runs)]
        x = coeff(pts, poses, sa, a)
        y = coeff(pts, poses, 6, j)
        z = coeff(pts, poses, sb, b)
        s, f, g = bound(x, z), bound(x, y), bound(y, z)
        require(s > 0, "bridge width")
        kx, kz = ((1 + (-t) // s) if t <= 0 else 0 for t in (g, f))
        r = 1 + kx + kz
        require(r <= 4096, "test amplitude")
        add(x, sa, y, 6, w, r)
        add(y, 6, z, sb, w, r)
        add(x, sa, z, sb, -w, r)
        polynomial[()] -= w * 1024
        factors.append([e, j, kx, kz, r])
    divisor = 1 << (total - 1).bit_length()
    quantized = {key: w // divisor for key, w in polynomial.items() if w}
    quantized[()] = quantized.get((), 0) - 406
    active = sorted(set(chain.from_iterable(quantized)))
    require(len(active) <= 8, "small sample")
    minimum = extrema(quantized, (dict(zip(active, vals)) for vals in product((-1, 1), repeat=len(active))))
    return max(0, minimum) * divisor // total, factors


def main():
    e = Extended()
    disk = v.bodies()[0][0]
    smaller = [(4*x//5, 4*y//5) for x, y in disk]
    pts = [smaller] * 6 + [disk]
    bonus = [[0] * len(p) for p in pts]
    for i, p in enumerate(pts):
        require(e.lib.put(i, len(p), (v.I * (2 * len(p)))(*chain.from_iterable(p)),
                          (v.I * len(p))(*bonus[i])) == 1, "test points")
        e.v[i*8+4] = Q
    # The first bridge is 500 -> 553. Index 515 is in its polar sector;
    # 460 is outside it before the convex combination is taken.
    runs = [(0, 0, 500), (2, 553, 1510)]
    e.v[18:20] = [Q//7000, Q//9000]
    e.v[22:24] = [Q//30000, Q//10000]
    e.v[50:52] = [Q//5000, Q//8000]
    e.v[54:56] = [Q//20000, Q//8000]
    results = []
    for columns in ([(1, 255, 0)], [(1, 0, 515)], [(1, 0, 460)], [(1, 0, 610)],
                    [(1, 0, 1280)],
                    [(2**32 - 1, 0, 460), (513, 0, 515), (123, 255, 0)]):
        new, _ = encode(runs, columns)
        expected, factors = oracle(pts, bonus, e.v, columns, runs)
        code = e.lib.augmented(new, len(new), e.v, 3*Q, e.out)
        require(code == 1 and e.out[0] == expected, (code, e.out[0], expected))
        results.append({"weights": [col[0] for col in columns], "bound": expected, "factors": factors})
    for bad_cols in ([(1, 255, 1)], [(1, 2, 515)], [(1, 0, 1536)]):
        bad, _ = encode(runs, bad_cols)
        require(e.lib.augmented(bad, len(bad), e.v, 3*Q, e.out) < 0, ("rejected index", bad_cols))
    table = v.read_table()[1]
    switched = []
    for j, index in ((0, 4), (1, 5), (0, 4)):
        e.bind(table[j])
        e.more(index)
        box = longer(list(table[j][-1]) + [(0, 32, 0, 0)] * 6)
        e.update(box)
        require(len(e.types) == len(e.prev) == 17 and e.extra == index, ("pose schema", index))
        spec = v.bodies()[index][2]
        require(e.v[52:56] == list(v.pose(1, spec["div"], box[14])), ("pose angle", index))
        require((e.v[48], e.v[50]) == v.pose(0, spec["lim"], box[15]), ("pose x", index))
        require((e.v[49], e.v[51]) == v.pose(0, spec["lim"], box[16]), ("pose y", index))
        switched.append([j, index, e.v[52], e.v[53]])
    require(switched[0] == switched[2] and switched[0][2:] != switched[1][2:], "refresh angle")
    print(json.dumps({
        "files": {p: hashlib.sha256(Path(p).read_bytes()).hexdigest() for p in
                  ("extra.c", "core7.h", ("extra.dll" if os.name=="nt" else "extra.so"), "augment.py")},
        "equal_bounds": results,
        "rejected_bad_indices": 3,
        "pose_slot_switches": switched,
    }, indent=2))


if __name__ == "__main__":
    main()
