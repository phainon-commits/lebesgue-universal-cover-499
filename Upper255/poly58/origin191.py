"""Checks for the initial three-angle reduction with a merged top edge.
The endpoint formulas below are adapted from prec28/base/source/geometry.py.
Only the first (upper) part and the symmetry and incidence checks are used.
The two interval overlaps at identities test consistency. The exact values
come from the defining equations, proved in the accompanying text.
"""
from pathlib import Path
from fractions import Fraction
import json,sys

HERE=Path(__file__).resolve().parent
BASE=HERE.parent/'prec28/base'
sys.path.insert(0,str(HERE))
sys.path.insert(0,str(BASE))
sys.path.insert(0,str(BASE/'source'))
from geometry import (Interval,vec,rotate,rotation_from_half_tangent,
                      verify_symmetries, verify_exit_logic, verify_return_symmetries)
from vary_roots import (region,iv,var,top,S,span,circle,sub,dot,rot,det,N,L,D,
                        j,k,v,w,r,mirror,mul,add,half,sq,norm,require)
from check60 import FIX


def endpoints(a, b0, c0, tangent, report, eps):
    def positive(name, margin):
        margin = Interval.of(margin)
        report[name] = margin.bounds()
        if margin.lo <= 0:
            raise ValueError(f"{name}: strict positivity unproved {report[name]}")

    eps = Interval.of(eps)
    half = Fraction(1, 2)
    r = Interval.of(3).sqrt() / 2
    u, v, w = vec(1, 0), vec(half, r), vec(-half, r)
    j, k = v.j(), -w.j()
    top = r / 3
    f, e = vec(-r, half), vec(-r, -half)

    def mirror(z):
        return v * (2 * v.dot(z)) - z

    def N(b):
        return -v * half + j * b

    def L(c):
        return -w * half + k * c

    def M(d):
        return vec(-half, d)

    def D(c, label):
        rad = 1 - (Fraction(3, 4) + r * c).sq()
        positive("D radicand at " + label, rad)
        return -r / 2 + c / 2 + rad.sqrt()

    def circles(m, l):
        difference = l - m
        return (m + l) * half + difference.j() * (1 / difference.norm_sq() - Fraction(1, 4)).sqrt()

    def X(b, c):
        return circles(N(b), L(c))

    positive("a > 0", a)
    positive("b0 > 0", b0)
    positive("a - b0", a - b0)
    positive("c0 - a", c0 - a)
    cosine_delta, sine_delta = rotation_from_half_tangent(tangent)
    positive("tan(delta/2) > 0", tangent)
    positive("delta below half the angle-selection shift", cosine_delta - r)
    cosine_psi, sine_psi = rotation_from_half_tangent(2 * a)
    positive("psi > 0 via sine", sine_psi)
    positive("psi below 30 degrees via cosine", cosine_psi - r)
    cosine_sigma = r * cosine_psi + sine_psi / 2
    sine_sigma = cosine_psi / 2 - r * sine_psi
    positive("cos sigma > 0", cosine_sigma)
    positive("sin sigma > 0", sine_sigma)
    d0, da = D(c0, "c0"), D(a, "a")
    positive("d0 - c0", d0 - c0)
    positive("D(a) - d0", da - d0)
    positive("r/3 - D(a)", top - da)
    positive("both partial derivatives of Gu (3) on the parameter square", r + 2 * a - top)

    p = vec(cosine_psi, -sine_psi)
    q = rotate(p, half, r)
    nAminus = mirror(q)
    nEminus = rotate(e, cosine_sigma, -sine_sigma)
    Z, H = vec(half, -a), vec(-half, -a)
    Zb = N(-a) + v
    R0 = f / (2 * cosine_sigma)
    s0 = (1 - (half - R0.x).sq()).sqrt() - R0.y
    positive("s0 > 0", s0)
    positive("a - s0", a - s0)
    Zs = vec(half, -s0)
    positive("epsilon", eps)
    m = half - eps - e.dot(Z)
    Ue = Z + e * m - e.j() * (1 - m.sq()).sqrt()
    Te = circles(Zs, Zb)
    Ie, Ic, G = Zb - q, M(a) + p, L(da)
    F, B, Dstar = vec(-half, top), vec(half, top), vec(0, -2 * top)
    Pr, Pl = N(a) + v, G + w
    I, Q, R, U = X(a, a), L(a), X(b0, c0), X(-b0, d0)
    h = R - Q
    hh = h.norm_sq()
    positive("|R-Q|^2 - 1", hh - 1)
    T = Q + (h - h.j() * (hh - 1).sqrt()) / hh

    def branch_rad(z, direction):
        return 1 - (direction.dot(z) + half).sq()

    def branch_value(z, direction, transverse):
        return transverse.dot(z) - branch_rad(z, direction).sqrt()

    beta_T = branch_value(T, v, j)
    positive("a - beta(T)", a - beta_T)
    positive("beta(T) - b0", beta_T - b0)
    V = X(-beta_T, da)

    for label, z in (("I", I), ("T", T), ("R", R), ("U", U), ("V", V)):
        positive(label + " beta radicand", branch_rad(z, v))
        positive(label + " chi radicand", branch_rad(z, w))

    Rn, Rl = R - N(b0), R - L(c0)
    Un, Ul = U - N(-b0), U - L(d0)
    Vn, Vl = V - N(-beta_T), V - G
    for name, radius, transverse in (
        ("I beta", I - N(a), j), ("I chi", I - Q, k),
        ("T chi", T - Q, k), ("R beta", Rn, j), ("R chi", Rl, k),
        ("U beta", Un, j), ("U chi", Ul, k), ("V beta", Vn, j), ("V chi", Vl, k),
    ):
        positive(name + " branch radius projection", radius.dot(transverse))

    positive("RT initial beta derivative numerator", Rn.dot(T - R))
    positive("RT initial negative chi derivative numerator", Rl.dot(R - T))
    positive("RU final negative beta derivative numerator", Un.dot(R - U))
    positive("RU initial chi derivative numerator", Rl.dot(U - R))

    # Solve the differentiated two circle equations at s=-1.
    z_prime = (T - R) * half
    b_prime = -Rn.dot(z_prime) / Rn.dot(j)
    chi_prime = Rl.dot(z_prime) / Rl.dot(k)
    c_prime = -(r + 2 * c0 - d0) / (r + 2 * d0 - c0) * chi_prime
    denominator = Un.det(Ul)
    positive("Gamma initial circle Jacobian", denominator)
    gamma_prime = (Un.j() * (Ul.dot(k) * c_prime) -
                   Ul.j() * (Un.dot(j) * b_prime)) / denominator
    positive("Gamma initial -x derivative", -gamma_prime.x)
    positive("Gamma initial -y derivative", -gamma_prime.y)

    def normal(x, y):
        return -(y - x).j()

    rows = (
        ("lower left", (-u, Ue - Z, normal(Ue, Te), Te - Zb, -q, -v)),
        ("lower right", (-w, G - M(a), p, u)),
        ("top", (v, I - N(a), I - Q, T - Q, normal(R, U), -gamma_prime.j(), Vl, w)),
    )
    for name, row in rows:
        if name == "top":
            # R lies on TU by the second root equation, not by a floating comparison.
            cross = row[3].det(row[4])
            require(cross.lo <= 0 <= cross.hi, "merged normal incompatible")
            report["aligned normals"] = cross.bounds()
            positive("merged orientation", row[3].dot(row[4]))
            row = row[:4] + row[5:]
        for i in range(1, len(row) - 1):
            positive(f"{name} sector start to {i}", row[0].det(row[i]))
            positive(f"{name} sector {i} to end", row[i].det(row[-1]))
        for i, (first, second) in enumerate(zip(row, row[1:])):
            positive(f"{name} successive normals {i}-{i + 1}", first.det(second))

    lines = (
        ("FH", F, H, -u), ("UeTe", Ue, Te, normal(Ue, Te)),
        ("IeN", Ie, N(a), -q), ("ND", N(a), Dstar, -v),
        ("DG", Dstar, G, -w), ("IcZ", Ic, Z, p), ("ZB", Z, B, u),
        ("BPr", B, Pr, v), ("TR", T, R, T - Q), ("RU", R, U, normal(R, U)),
        ("PlF", Pl, F, w),
    )
    for label, start, end, expected_normal in lines:
        positive(label + " line right normal orientation", normal(start, end).dot(expected_normal))
        positive(label + " line has origin on its left", start.det(end))

    arcs = (
        ("HUe", H - Z, Ue - Z), ("TeIe", Te - Zb, Ie - Zb),
        ("GIc", G - M(a), Ic - M(a)), ("PrI", Pr - N(a), I - N(a)),
        ("IT", I - Q, T - Q), ("VPl", Vl, Pl - G),
    )
    for label, rad1, rad2 in arcs:
        positive(label + " arc determinant", rad1.det(rad2))
        positive(label + " arc dot product", rad1.dot(rad2))

    for label, endpoint in (("I", I), ("T", T)):
        positive(label + " arc normal -x", -(endpoint - Q).x)
        positive(label + " arc normal y", (endpoint - Q).y)
    for label, start, end in (("TR", T, R), ("RU", R, U)):
        positive(label + " decreasing x", start.x - end.x)
        positive(label + " decreasing y", start.y - end.y)
    positive("Vl in second quadrant -x", -Vl.x)
    positive("Vl in second quadrant y", Vl.y)
    positive("V.y > 0", V.y)
    positive("v dot V + 1/2 > r", v.dot(V) + half - r)
    positive("v dot V > 0", v.dot(V))
    positive("k dot V > 0", k.dot(V))
    positive("all top rectangle points have w projection > 0", r * V.y)
    positive("all top rectangle points have j projection > 0", V.y / 2)

    # The other endpoint of each following weak arc projection is an exact
    # zero when its radius is +/-u, +/-q, +/-p, v, or w.
    positive("HUe terminal normal down", -(Ue - Z).y)
    positive("v dot Jq", v.dot(q.j()))
    positive("TeIe initial normal dot Jq", (Te - Zb).dot(q.j()))
    positive("u dot Jp", u.dot(p.j()))
    positive("GIc initial normal negative dot Jp", -(G - M(a)).dot(p.j()))
    positive("GIc initial normal dot k", (G - M(a)).dot(k))
    positive("PrI terminal normal dot j", (I - N(a)).dot(j))
    positive("VPl initial normal dot k", Vl.dot(k))
    positive("A^- normal x", nAminus.x)
    positive("A^- normal y", nAminus.y)
    positive("A^- normal dot V > 1/2", nAminus.dot(V) - half)

    positive("Te past E^0 cut", e.dot(Te) - half)
    positive("Ue short of E^0 cut", half - e.dot(Ue))
    positive("Ue past E^- cut", nEminus.dot(Ue) - half)
    positive("Te past E^- cut", nEminus.dot(Te) - half)
    positive("Ue below Zs", -s0 - Ue.y)
    positive("Te below Zs", -s0 - Te.y)
    positive("lower chord clears circle at Te", (Te - Zs).dot(Ue - Te))
    offset = R0 - Zs
    positive("R0-Zs points up", offset.y)
    positive("(R0-Zs) dot f", offset.dot(f))
    positive("lower chord F dual orientation",
             offset.dot(f.j()) * cosine_sigma - offset.dot(f) * sine_sigma)

    # The half-plane dual replaces the two-disk bound in Gu §2.
    n0, n1, n2 = (rotate(n, cosine_delta, sine_delta) for n in (u, v, w))
    H0 = L(c0) - M(d0)
    determinant = (-w).det(H0)
    positive("dual basis determinant", determinant)
    alpha = (-n2).det(H0) / determinant
    mu = (-w).det(-n2) / determinant
    positive("dual alpha", alpha)
    positive("dual mu", mu)
    positive("dual H0 points down", -H0.y)
    Gb, Gc = Un / Un.dot(j), Ul / Ul.dot(k)
    gy = mirror(n0) + Gb * sine_delta - Gc * (mu * H0.y)
    val_U = mirror(U).dot(n0) - N(b0).dot(n1) - half - alpha / 2 - mu * (1 + H0.dot(M(d0)))
    # This value vanishes by the first root equation and the phase choice.
    require(val_U.lo <= 0 <= val_U.hi, "terminal dual incompatible")
    report["dual val(U)"] = val_U.bounds()
    positive("dual val(R)", val_U + gy.dot(R - U))
    positive("dual gy dot R", gy.dot(R))
    positive("dual gy dot U", gy.dot(U))
    verify_symmetries(report)

def enclosure(a):
    return Interval(Interval.of(Fraction(a.l,S)).lo,Interval.of(Fraction(a.h,S)).hi)


def verify(changed=None):
    changes=changed or {}
    a=iv(FIX)
    reg=region(a,radii=[iv('1e-29')]*3,steps=6)
    b,c,old=reg['x']
    E=span('.0002946751037390184899','.0002946751037390184900')
    computed,_,col,R,U,Q,T,gamma=top(reg['h'],b,c)
    for i,(z,l,h) in enumerate(((a,'.125310885334','.125310885335'),
                                (b,'.036824','.036855'),(c,'.125680','.125703'),
                                (old,'.000279','.0002798'))):
        require(iv(l).h<z.l and z.h<iv(h).l,('range',i))
    reflected=mirror(U)
    phase=(reflected[0],reflected[1]-b-c)
    require(min(t.l for t in phase)>0,'phase')
    tg=phase[1]/(half+phase[0])
    delta=changes.get('delta',tg)
    chord=changes.get('lower',E)
    signs=verify_exit_logic()
    actions=verify_return_symmetries()
    require(signs['patterns']==729 and len(actions)==12,'exhaustive')
    report={}
    endpoints(enclosure(a),enclosure(b),enclosure(c),enclosure(delta),report,enclosure(chord))
    require(Fraction(report['dual val(R)'][0])>Fraction('.0000248'),'open chord')
    n=sub(T,Q)
    t=rot(n)
    ru=norm(sub(U,R)).root()
    require(iv('.04131').h<ru.l and ru.h<iv('.04132').l,'included open chord')
    for eq in (a-computed,col,dot(n,sub(R,T)),dot(n,sub(U,R)),norm(n)-1,norm(phase)-half*half):
        require(eq.l<=0<=eq.h,'root identities')
    require(dot(sub(U,R),sub(R,T)).l>0,'order')
    require(n[0].h<0<n[1].l and t[0].h<0 and t[1].h<0 and
            (U[0]-iv(changes.get('extent','.04445'))*t[0]).h<0,'extended segment')
    tg0=span('.052865428334900335','.052865428334900338')
    cs,sn=circle(tg0)
    gain=cs*U[1]+sn*U[0]-iv('.0204')-half
    require((gain-iv(changes.get('projection','.00642'))).l>0,'projection')
    # Prove regularity, curvature and both branch signs throughout Gamma.
    cells=64
    minima={}
    for i in range(cells):
        s=var(span(Fraction(i,cells),Fraction(i+1,cells)),0)
        curve=gamma(s)
        y=tuple(q.v for q in curve)
        dy=tuple(q.d[0] for q in curve)
        ddy=tuple(q.h[0] for q in curve)
        z=add(R,mul(s.v,sub(T,R)))
        B=dot(j,z)-(1-sq(half+dot(v,z))).root()
        C=dot(k,z)-(1-sq(half+dot(w,z))).root()
        tests={'tangent x':-dy[0],'tangent y':-dy[1],
               'curvature':det(dy,ddy)-iv(changes.get('curvature','0')),
               'first radius':dot(sub(y,N(-B)),j),
               'second radius':dot(sub(y,L(D(C))),k)}
        for key,v0 in tests.items():
            require(v0.l>0,key)
            minima[key]=min(minima.get(key,v0.l),v0.l)
    return dict(status='PASS',inputs=[x.rep() for x in (a,b,c,old,E,tg)],n=[x.rep() for x in n],
                projection=gain.rep(),chord_length=ru.rep(),cells=cells,minima=minima,scale=S,signs=signs,actions=actions,
                endpoint_count=len(report),endpoints=report,contraction=reg['rows'])

def controls():
    checks=[('terminal dual incompatible',dict(delta=iv('.052'))),
            ('epsilon',dict(lower=iv('-.0001'))),
            ('curvature',dict(curvature='.004')),
            ('extended segment',dict(extent='.14')),
            ('projection',dict(projection='.00655'))]
    rejected=[]
    for tag,change in checks:
        try:verify(change)
        except ValueError as exc:
            require(str(exc).split(':')[0]==tag,('wrong rejection',tag,str(exc)))
            rejected.append(tag)
        else:raise ValueError(('accepted',tag))
    return rejected

if __name__=='__main__':
    result=verify()
    result['rejected']=controls()
    print(json.dumps(result,sort_keys=True))
