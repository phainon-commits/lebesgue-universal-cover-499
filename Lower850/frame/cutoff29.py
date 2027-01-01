"""Independent rational translation cutoff for a disk and a Reuleaux triangle."""

from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction as F
import json
from math import isqrt
import os
from pathlib import Path

S = 1 << 40
RHO = F(1441, 20000)
END = F(577351, 1000000)
ANCHORS = (F(0), *(F(1, 2**i) for i in range(10, 1, -1)), F(3, 8), F(1, 2), END)
TARGET = F('0.8390831')
HERE = Path(__file__).resolve().parent


def require(condition, why):
    if not condition:
        raise ValueError(why)


@dataclass(frozen=True)
class Sample:
    x: int
    y: int
    moving: int


@dataclass(frozen=True)
class Plane:
    c: int
    x: int
    y: int


def disk_unit(q):
    return (1 - q*q) / (1 + q*q), 2*q / (1 + q*q)


def check_sample(p):
    if p.moving == 0:
        require(4*(p.x*p.x + p.y*p.y) <= S*S, 'disk point outside')
        return
    require(p.moving == 1, 'sample label')
    r = isqrt(3*S*S)
    # Coordinates of the three exact centers, outward bounded on a 6*S grid.
    centers = ((-(r+1), -r, -3*S), (2*r, 2*(r+1), 0), (-(r+1), -r, 3*S))
    for lo, hi, cy in centers:
        dx = max(abs(6*p.x-lo), abs(6*p.x-hi))
        dy = 6*p.y-cy
        require(dx*dx + dy*dy <= 36*S*S, 'Reuleaux point outside')


def samples(disk, arcs):
    require(1 <= disk <= 2048 and 1 <= arcs <= 2048, 'sample resolution outside budget')
    r = F(isqrt(3*S*S), S)

    def grid(x, y, label):
        return Sample((S-16)*x // 1, (S-16)*y // 1, label)

    outer = []
    for j in range(disk):
        x, y = disk_unit(F(j, disk))
        for a, b in ((x,y),(-y,x),(-x,-y),(y,-x)):
            outer.append(grid(a/2, b/2, 0))

    inner = [grid(-r/6,-F(1,2),1), grid(r/3,F(0),1), grid(-r/6,F(1,2),1)]
    for j in range(arcs + 1):
        x, y = disk_unit(F(27, 100) + F(73*j, 100*arcs))
        inner.extend((grid(x-r/6, y-F(1,2), 1),
                      grid(-x/2-r*y/2+r/3, r*x/2-y/2, 1),
                      grid(-x/2+r*y/2-r/6, -r*x/2-y/2+F(1,2), 1)))
    result = tuple(dict.fromkeys(outer + inner))
    for p in result:
        check_sample(p)
    return result


def turn(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])


def bracket(a, b):
    return a[0]*b[1] - a[1]*b[0]


def walk(points):
    stack = []
    for p in points:
        while len(stack) > 1 and turn(stack[-2], stack[-1], p) <= 0:
            stack.pop()
        stack.append(p)
    return stack


def hull(points):
    order = sorted(points, key=lambda v: (v[0], v[1], v[2].moving))
    unique = []
    for p in order:
        if not unique or p[:2] != unique[-1][:2]:
            unique.append(p)
    return walk(unique)[:-1] + walk(reversed(unique))[:-1]


def in_polygon(p, ngon):
    a = ngon[0]
    if turn(a, ngon[1], p) < 0 or turn(a, ngon[-1], p) > 0:
        return False
    lo, hi = 1, len(ngon)-1
    while hi-lo > 1:
        j = (lo+hi)//2
        if turn(a, ngon[j], p) >= 0:
            lo = j
        else:
            hi = j
    return turn(ngon[lo], ngon[hi], p) >= 0


def audit_polygon(ngon, points):
    require(len(ngon) >= 3, 'empty or degenerate hull')
    edges = tuple(zip(ngon, ngon[1:] + ngon[:1]))
    require(all(bracket(a,b) > 0 for a,b in edges), 'nonpositive midpoint fan')
    require(sum(a[1] < 0 <= b[1] for a,b in edges) == 1, 'wrong midpoint winding')
    require(all(turn(ngon[j-2], ngon[j-1], ngon[j]) > 0 for j in range(len(ngon))),
            'nonconvex support polygon')
    raw = set(points)
    require(all(p in raw for p in ngon), 'non-sample support vertex')
    require(all(in_polygon(p, ngon) for p in raw), 'support polygon omitted an exterior sample')


def edge_plane(p, q):
    return Plane(p.x*q.y-p.y*q.x, p.moving*q.y-q.moving*p.y, q.moving*p.x-p.moving*q.x)


@dataclass(frozen=True)
class Support:
    plane: Plane
    edges: tuple
    cap_twice_scaled: int


def sector_bonus(a, b, e):
    """Lower bound of twice the disk-sector-minus-triangle area, scaled by S²."""
    bound = 8*e.c**3 // (3*S**4)
    dot = a.x*b.x + a.y*b.y
    if dot >= e.c:
        z = F(e.c, dot)
        z2 = z*z
        theta_lo = z * (1 - z2/3 + z2*z2/5 - z2*z2*z2/7)
        bound = max(bound, theta_lo*S*S//4 - e.c)
    return bound


def at_center(body, q):
    u, v = q.numerator, q.denominator
    den = RHO.denominator*(v*v+u*u)
    x = RHO.numerator*S*(v*v-u*u)
    y = RHO.numerator*S*2*u*v
    points = [(den*p.x+p.moving*x, den*p.y+p.moving*y, p) for p in body]
    ngon = hull(points)
    audit_polygon(ngon, points)
    vertices = [p[2] for p in ngon]
    edges = tuple(edge_plane(a,b) for a,b in zip(vertices, vertices[1:]+vertices[:1]))
    plane = Plane(sum(e.c for e in edges), sum(e.x for e in edges), sum(e.y for e in edges))
    bonus = sum(sector_bonus(a, b, e) for e,a,b in zip(edges, vertices, vertices[1:]+vertices[:1])
                if a.moving == b.moving == 0)
    return Support(plane, edges, bonus)


def quadratic_positive(a, b, c, lo, hi):
    """Positivity on the closed interval, including any internal minimum."""
    if not lo <= hi:
        raise ValueError('reversed parameter interval')
    if (a*lo+b)*lo+c <= 0 or (a*hi+b)*hi+c <= 0:
        return False
    return not (a > 0 and 2*a*lo < -b < 2*a*hi and 4*a*c <= b*b)


def above(plane, goal, lo, hi):
    m = plane.c-goal
    dx = RHO*S*plane.x
    dy = RHO*S*plane.y
    return quadratic_positive(m-dx, 2*dy, m+dx, lo, hi)


def prove_cell(support, goal, lo, hi, caps):
    if above(support.plane, goal, lo, hi):
        return 'shadow'
    if caps and support.cap_twice_scaled > 0 and above(
            support.plane, goal-support.cap_twice_scaled, lo, hi):
        # The normalized area is affine. The chosen fan is valid throughout
        # this cell only if every oriented adjacent bracket stays positive.
        if all(above(edge, 0, lo, hi) for edge in support.edges):
            return 'disk-sectors'
    return None


def verify_anchored(target, body, caps=True, refine=None):
    """A compact fixed certificate. A sector fan is used only next to its anchor."""
    require(0 < END < 1 and 3*END*END > 1, 'angular endpoint does not cover the sextant')
    require(0 < target < 1, 'invalid cutoff target')
    threshold = 2*S*S*target
    support = []
    stop = os.getenv('RESEARCH_GUARD_STOP_FILE')
    for q in ANCHORS:
        if stop and Path(stop).exists():
            raise SystemExit(75)
        support.append(at_center(body, q))
    def classify(all_support, left, right, lo, hi):
        if any(above(w.plane, threshold, lo, hi) for w in all_support):
            return 'shadow'
        if caps and (prove_cell(left, threshold, lo, hi, True) or
                     prove_cell(right, threshold, lo, hi, True)):
            return 'disk-sectors'
        return 'unresolved'

    choices = [classify(support, support[j], support[j+1], lo, hi)
               for j, (lo, hi) in enumerate(zip(ANCHORS, ANCHORS[1:]))]
    fine = {}
    if refine is not None and 'unresolved' in choices:
        # Only the first four narrow cells can trigger extra work in this
        # fixed certificate. Coarse supports stay valid for every cell.
        body_fine = refine()
        for j, result in enumerate(choices[:4]):
            if result != 'unresolved':
                continue
            for k in (j, j+1):
                if k not in fine:
                    if stop and Path(stop).exists():
                        raise SystemExit(75)
                    fine[k] = at_center(body_fine, ANCHORS[k])
            choices[j] = classify(tuple(support)+tuple(fine.values()), fine[j], fine[j+1],
                                  ANCHORS[j], ANCHORS[j+1])
    return dict(proved='unresolved' not in choices, target=str(target), rho=str(RHO),
                sample_points=len(body), anchors=len(ANCHORS), finer_anchors=list(fine), intervals=choices)


def verify(target, body, max_nodes, max_depth, caps=True):
    require(0 < END < 1 and 3*END*END > 1, 'angular endpoint does not cover the sextant')
    require(0 < target < 1 and max_nodes > 0 and max_depth >= 0, 'invalid cutoff target or budget')
    threshold = 2*S*S*target
    pending = [(F(0), END, 0)]
    count = dict(shadow=0, **{'disk-sectors': 0})
    explored = 0
    high = 0
    stop = os.getenv('RESEARCH_GUARD_STOP_FILE')
    while pending and explored < max_nodes:
        if stop and Path(stop).exists():
            raise SystemExit(75)
        lo, hi, depth = pending.pop()
        m = (lo+hi)/2
        high = max(high, depth)
        support = at_center(body, m)
        explored += 1
        witness = prove_cell(support, threshold, lo, hi, caps)
        if witness is not None:
            count[witness] += 1
        elif depth == max_depth:
            pending.append((lo, hi, depth))
            break
        else:
            pending.extend(((m,hi,depth+1),(lo,m,depth+1)))
    return dict(proved=not pending, target=str(target), rho=str(RHO), sample_points=len(body),
                cells=explored, depth=high, leaves=count, pending=len(pending),
                next_cell=[str(n) for n in pending[-1][:2]] if pending else None)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument('--target', type=F, default=TARGET)
    p.add_argument('--disk', type=int, default=512, help='disk points per quadrant')
    p.add_argument('--arcs', type=int, default=256, help='intervals per Reuleaux arc')
    p.add_argument('--nodes', type=int, default=512)
    p.add_argument('--depth', type=int, default=20)
    p.add_argument('--no-caps', action='store_true')
    p.add_argument('--coarse-only', action='store_true', help='omit the finer near-axis support polygons')
    p.add_argument('--adaptive', action='store_true', help='use closed parameter bisection instead of fixed anchors')
    opt = p.parse_args()
    if ((opt.adaptive and opt.nodes > 16 or opt.disk > 512 or opt.arcs > 256) and
            not os.getenv('RESEARCH_GUARD_STOP_FILE')):
        p.error('larger runs require the research guard')
    body = samples(opt.disk, opt.arcs)
    if opt.adaptive:
        result = verify(opt.target, body, opt.nodes, opt.depth, not opt.no_caps)
    else:
        finer = None if opt.coarse_only else lambda: samples(1024, 512)
        result = verify_anchored(opt.target, body, not opt.no_caps, finer)
    print(json.dumps(result, sort_keys=True))
    if not result['proved']:
        raise SystemExit(2)


if __name__ == '__main__':
    main()
