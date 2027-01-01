"""Exact-area outer polygon for the three-angle universal cover.

Run with no arguments to verify polygon.json. --emit prints the proposed
vertex file, --self-test also checks three deliberately corrupted inputs.
This route uses curve derivatives only through order two. It calls neither
the area quadrature nor the inverse-tangent routine. See POLYGON.md.
"""
import argparse
from fractions import Fraction as Q
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT))
import area
import geometry
import check

GRID = 10**12
TARGET = Q("0.84408099")
ARC_PARTS = {1: 14, 3: 28, 7: 30, 11: 265, 12: 33, 16: 90}
CURVE_PARTS = 24
SIGN_CELLS = 256


def require(ok, label):
    if not ok:
        raise ValueError(label)


def knots_on_arc(start, end, center, count):
    a, b = area.minus(start, center), area.minus(end, center)
    area.positive("short arc orientation", area.cross(a, b))
    area.positive("acute arc", area.dot(a, b))
    for i in range(count+1):
        radial = area.plus(area.scale(count-i, a), area.scale(i, b))
        unit = area.scale(1 / area.dot(radial, radial).sqrt(), radial)
        yield area.plus(center, unit), area.quarterturn(unit)


def knots_on_curve(boundary, count):
    # The same second-order tests as in section 9, without integration.
    for i in range(SIGN_CELLS):
        a, b = area.Interval.of(Q(i,SIGN_CELLS)), area.Interval.of(Q(i+1,SIGN_CELLS))
        cell = area.Interval(a.lo, b.hi)
        path, bn, bl = boundary.gamma(area.Series.variable(cell, 2), branches=True)
        velocity = tuple(x.c[1] for x in path)
        acceleration = tuple(2*x.c[2] for x in path)
        for value in (-velocity[0],-velocity[1],area.cross(velocity,acceleration),
                      bn.c[0],bl.c[0]):
            area.positive(f"curve sign on cell {i}",value)
    for i in range(count+1):
        path = boundary.gamma(area.Series.variable(Q(i,count),1))
        yield tuple(x.c[0] for x in path), tuple(x.c[1] for x in path)


def tips(knots):
    sequence = iter(knots)
    p, u = next(sequence)
    for q, v in sequence:
        d = area.positive("positive turn", area.cross(u, v))
        chord = area.minus(q, p)
        f = area.positive("forward tangent", area.cross(chord, v)/d)
        g = area.positive("backward tangent", area.cross(u, chord)/d)
        x = area.plus(p, area.scale(f, u))
        y = area.minus(q, area.scale(g, v))
        # Both enclose the same tangent intersection. Check overlap.
        for first, second in zip(x, y, strict=True):
            require(max(first.lo,second.lo)<=min(first.hi,second.hi), "inconsistent tip")
        yield x
        p, u = q, v


def enclosing_boxes():
    raw, par, bound = check.decode((ROOT/"certificate.json").read_text(encoding="utf-8-sig"))
    require(bound<TARGET,"incorrect fine target")
    geometry.verify(*(geometry.Interval.of(par[k]) for k in check.NAMES[:4]),
                    {}, par["epsilon"], check.HALF_TAN_GAMMA)
    geometry.verify_exit_logic()
    geometry.verify_return_symmetries()
    boundary = area.Boundary(par,par["epsilon"])
    vertices, arcs, _ = boundary.pieces()
    require(set(arcs)==set(ARC_PARTS) and len(vertices)==19, "unexpected boundary")
    points = list(vertices[:-1])
    for i, count in ARC_PARTS.items():
        points.extend(tips(knots_on_arc(vertices[i],vertices[i+1],arcs[i],count)))
    points.extend(tips(knots_on_curve(boundary,CURVE_PARTS)))
    boxes=[]
    for x,y in points:
        lo_x,lo_y=x.lo*GRID//area.SCALE,y.lo*GRID//area.SCALE
        hi_x,hi_y=-((-x.hi*GRID)//area.SCALE),-((-y.hi*GRID)//area.SCALE)
        require(0<=hi_x-lo_x<=2 and 0<=hi_y-lo_y<=2,"overly wide point enclosure")
        boxes.append((lo_x,lo_y,hi_x,hi_y))
    return raw, boxes


def turn(p,q,z):
    return (q[0]-p[0])*(z[1]-p[1])-(q[1]-p[1])*(z[0]-p[0])


def proposed_hull(boxes):
    # Generation only. Containment is tested by integer inequalities.
    points=sorted(set((x,y) for l,b,r,t in boxes for x in (l,r) for y in (b,t)))
    def chain(items):
        result=[]
        for p in items:
            while len(result)>=2 and turn(result[-2],result[-1],p)<=0:
                result.pop()
            result.append(p)
        return result[:-1]
    return [list(p) for p in chain(points)+chain(reversed(points))]


def doubled_area(vertices):
    return sum(p[0]*q[1]-p[1]*q[0] for p,q in zip(vertices,vertices[1:]+vertices[:1]))

def proposed(raw,boxes):
    vertices=proposed_hull(boxes)
    return dict(certificate=raw,denominator=GRID,vertices=vertices,
                doubled_grid_area=doubled_area(vertices))


def audit(payload,raw,boxes,target=TARGET):
    require(isinstance(payload,dict) and set(payload)=={
        "certificate","denominator","vertices","doubled_grid_area"},"unexpected polygon keys")
    require(payload["certificate"]==raw,"certificate mismatch")
    require(type(payload["denominator"]) is int and payload["denominator"]==GRID,"incorrect grid")
    vertices=payload["vertices"]
    require(isinstance(vertices,list) and 3<=len(vertices)<=2000,"unexpected vertex count")
    require(all(isinstance(p,list) and len(p)==2 and all(
        type(x) is int and abs(x)<=GRID for x in p) for p in vertices),"invalid integer point")
    require(len(set(map(tuple,vertices)))==len(vertices),"repeated vertex")
    n=len(vertices)
    for i,p in enumerate(vertices):
        q=vertices[(i+1)%n]
        # Every directed edge has all the other vertices strictly on its left.
        # Together with distinctness this proves the boundary is the convex hull.
        for j,z in enumerate(vertices):
            if j!=i and j!=(i+1)%n:
                require(turn(p,q,z)>0,"polygon not strictly counterclockwise convex")
        # Minimize the determinant over each box at the minimizing corner.
        for l,b,r,t in boxes:
            x = r if q[1]>p[1] else l
            y = b if q[0]>p[0] else t
            require(turn(p,q,(x,y))>=0,"box outside polygon")
    da=doubled_area(vertices)
    require(type(payload["doubled_grid_area"]) is int and da==payload["doubled_grid_area"],
            "shoelace mismatch")
    value=Q(da,2*GRID*GRID)
    require(0<value<target,"exact polygon area above or equal to threshold")
    magnitude=10**25
    scaled=value*magnitude
    require(scaled.denominator==1,"decimal output inexact")
    return {"status":"PASS","vertices":n,"grid_denominator":GRID,
            "integer_shoelace_sum":da,"area_fraction":str(value),
            "exact_area":f"{scaled.numerator//magnitude}.{scaled.numerator%magnitude:025d}",
            "target":str(target),"boundary_junctions":18,"arc_subdivisions":list(ARC_PARTS.values()),
            "algebraic_curve_subdivisions":CURVE_PARTS,"second_order_sign_cells":SIGN_CELLS,
            "boxes":len(boxes),"vertex_tests":n*(n-2),"box_tests":n*len(boxes),
            "scope":"Outer containment uses the tangent-triangle lemma and the covering proof."}


def negative_cases(payload,raw,boxes):
    base=payload["vertices"]
    receipts=[]
    for name,v,target,reason in (
            ("drop one vertex",base[1:],TARGET,"box outside polygon"),
            ("reverse cycle",list(reversed(base)),TARGET,"polygon not strictly counterclockwise convex"),
            ("tighten to exact area",base,Q(doubled_area(base),2*GRID**2),
             "exact polygon area above or equal to threshold")):
        try:
            audit(dict(payload,vertices=v,doubled_grid_area=doubled_area(v)),raw,boxes,target)
        except ValueError as error:
            require(str(error)==reason,"wrong refusal "+str(error))
            receipts.append({"case":name,"rejected":True,"reason":reason})
        else:
            raise ValueError("unexpected acceptance: "+name)
    return receipts


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file",type=Path,nargs="?",default=ROOT/"polygon.json")
    parser.add_argument("--emit",action="store_true")
    parser.add_argument("--self-test",action="store_true")
    args=parser.parse_args()
    try:
        raw,boxes=enclosing_boxes()
        if args.emit:
            payload=proposed(raw,boxes)
        else:
            payload=json.loads(args.file.read_text(encoding="utf-8-sig"),object_pairs_hook=check.unique)
        report=audit(payload,raw,boxes)
        if args.self_test:
            report["negative_controls"]=negative_cases(payload,raw,boxes)
        print(json.dumps(payload if args.emit else report,indent=2))
    except (ArithmeticError,OSError,TypeError,ValueError) as exc:
        print(f"FAIL: {exc}",file=sys.stderr)
        return 1
    return 0


if __name__=="__main__":
    raise SystemExit(main())
