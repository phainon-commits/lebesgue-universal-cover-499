"""Standalone exact integer/Rational check for the R3 translation cutoff."""

import json
from fractions import Fraction
from math import factorial, isqrt

SCALE = 1 << 64
RHO = Fraction(72050, 10**6)
DISK_COUNT = 512
ARC_COUNT = 128
DIRECTION_COUNT = 1024
ERROR = Fraction(1, 1 << 44)
TARGET = Fraction(83902, 10**5)


def require(condition, error):
    if not condition:
        raise ValueError(error)


def atan_bounds(divisor, count):
    partial = sum(
        (Fraction((-1) ** index, (2 * index + 1) * divisor ** (2 * index + 1))
         for index in range(count)),
        Fraction(),
    )
    next_term = Fraction((-1) ** count, (2 * count + 1) * divisor ** (2 * count + 1))
    return sorted((partial, partial + next_term))


def pi_bounds():
    a, b = atan_bounds(5, 24)
    c, d = atan_bounds(239, 24)
    return 16 * a - 4 * d, 16 * b - 4 * c


PI_LOW, PI_HIGH = pi_bounds()


def seed(turn):
    """Approximate exp(i*pi*turn), with a strict one-unit error per coordinate."""
    turn = (turn + 1) % 2 - 1
    x = turn * (PI_LOW + PI_HIGH) / 2
    angle_error = abs(turn) * (PI_HIGH - PI_LOW) / 2
    value = [Fraction(1), Fraction(0)]
    term = Fraction(1)
    order = 44
    for degree in range(1, order + 1):
        term *= x / degree
        value[degree % 2] += (-1) ** (degree // 2) * term
    total_error = angle_error + abs(x) ** (order + 1) / factorial(order + 1)
    quantized = tuple(int((part * SCALE + Fraction(1, 2)) // 1) for part in value)
    for part, integer in zip(value, quantized):
        require(
            abs(part - Fraction(integer, SCALE)) + total_error < Fraction(1, SCALE),
            "seed rounding bound",
        )
    return quantized


def rotations(initial, increment, count):
    """Yield samples whose vector errors after j steps are < (5*j+2)/SCALE."""
    require(5 * count + 2 < SCALE // 2, "rotation error induction")
    x, y = seed(initial)
    u, v = seed(increment)
    for _ in range(count):
        yield x, y
        x, y = (x * u - y * v) // SCALE, (x * v + y * u) // SCALE


def det(p, q):
    return p[0] * q[1] - p[1] * q[0]


def turn(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def half_chain(points):
    chain = []
    for p in points:
        while len(chain) >= 2 and turn(chain[-2], chain[-1], p) <= 0:
            chain.pop()
        chain.append(p)
    return chain


def fan_twice_area(points):
    # The convex hull routine selects witnesses. The independent fan predicates
    # below suffice to prove the lower bound even if witness selection changes.
    order = sorted(set(points))
    polygon = half_chain(order)[:-1] + half_chain(reversed(order))[:-1]
    require(len(polygon) >= 3, "degenerate fan")
    edges = list(zip(polygon, polygon[1:] + polygon[:1]))
    brackets = [det(a, b) for a, b in edges]
    require(min(brackets) > 0, "positive brackets")
    require(sum(a[1] < 0 <= b[1] for a, b in edges) == 1, "one turn")
    return sum(brackets)


def sampled_bodies():
    disk = [(0, 0)]
    disk.extend((x // 2, y // 2) for x, y in rotations(
        Fraction(0), Fraction(2, DISK_COUNT), DISK_COUNT,
    ))
    r = isqrt(SCALE * SCALE // 3)
    centers = [((-r) // 2, -SCALE // 2), (r, 0), ((-r) // 2, SCALE // 2)]
    triangle = []
    for i, (cx, cy) in enumerate(centers):
        triangle.extend((cx + x, cy + y) for x, y in rotations(
            Fraction(4 * i + 1, 6), Fraction(1, 3 * ARC_COUNT), ARC_COUNT,
        ))
    return disk, triangle


def check():
    require(max(DISK_COUNT, ARC_COUNT, DIRECTION_COUNT + 1) * 12 + 12 < SCALE * ERROR,
            "uniform witness rounding budget")
    require(Fraction(13, 20) > RHO and 3 * (Fraction(13, 20) - RHO) ** 2 > 1,
            "width budget")
    disk, triangle = sampled_bodies()
    twofold_minimum = None
    minimum_index = None
    radial_grid = rotations(Fraction(0), Fraction(1, 3 * DIRECTION_COUNT), DIRECTION_COUNT + 1)
    for i, (x, y) in enumerate(radial_grid):
        tx = x * RHO.numerator // RHO.denominator
        ty = y * RHO.numerator // RHO.denominator
        twice = fan_twice_area(disk + [(u + tx, v + ty) for u, v in triangle])
        if twofold_minimum is None or twice < twofold_minimum:
            twofold_minimum, minimum_index = twice, i
    min_sample_area = Fraction(twofold_minimum, 2 * SCALE**2)
    max_shift = RHO * PI_HIGH / (6 * DIRECTION_COUNT)
    expansion = 1 + 2 * ERROR
    certified_limit = (
        min_sample_area - expansion * Fraction(13, 10) * max_shift
    ) / expansion**2
    require(certified_limit > TARGET, "cutoff area target not proved")
    print(json.dumps({
        "rho": str(RHO),
        "target": str(TARGET),
        "directions": DIRECTION_COUNT + 1,
        "disk_witnesses_including_origin": len(disk),
        "reuleaux_witnesses": len(triangle),
        "minimum_fan_index": minimum_index,
        "minimum_fan_area": str(min_sample_area),
        "rounding_budget": str(ERROR),
        "certified_area_lower_bound": str(certified_limit),
        "area_lower_bound_dec_floor_1e15": certified_limit * 10**15 // 1,
    }, indent=2))


if __name__ == "__main__":
    check()
