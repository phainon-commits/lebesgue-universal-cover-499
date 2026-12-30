"""Five right supports, reflected cutoffs and interval tests for the two turns."""

from fractions import Fraction as F
import json
from pathlib import Path
import sys

NB = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"angle70"))
sys.path.insert(0, str(NB / "local42" / "top44"))
from top44 import D, Dprime, I, N, add, dot, half, iv, middle, r, require, rot, span, sq, sy
from envelope70 import intersections


def lower(x, y):
    return I(min(x.l, y.l), min(x.h, y.h))


def upper(x, y):
    return I(max(x.l, y.l), max(x.h, y.h))


def pos(x):
    return upper(x, iv(0))


def verify(early="180", middle_depth=".24", middle_slope="90.51", step=".00006", cpad="0", clipdepth=".893", clipslope="7.59"):
    geo = middle()
    a, p, q = (geo[name] for name in ("a", "p", "q"))
    e = iv(step)
    R, rho, alpha = (iv(x) for x in (early, middle_depth, middle_slope))
    reach = R*e
    qpoint = add(N(a), q)
    gamma, px = -p[1], p[0]
    G = q[1]/r
    S = q[0]+q[1]/(2*r)
    S0 = dot(q, add((iv(0), -a/r), rot(qpoint)))
    A = px-3*gamma/(2*r)
    d0 = D(a)
    x3=iv(".157")/(1-sq(iv(".157"))).root()
    pieces=[(iv(0),R),(rho,alpha),(iv(clipdepth),iv(clipslope)),(iv(".9997"),iv("3.374")),(iv("1.002"),iv("3.3031"))]
    joins=intersections(pieces,x3,require)
    nodes=[(x,pc,sl) for x,pc,sl,_,_ in joins]
    nodes.append((x3,*pieces[-1]))
    route_tops = []
    checks = {}

    def check(label, value, lo=None, hi=None):
        if lo is not None:
            require(iv(lo).h < value.l, (label, value.rep(), lo))
        if hi is not None:
            require(value.h < iv(hi).l, (label, value.rep(), hi))
        checks[label] = value.rep()

    def T(B, z=0):
        return (2*(gamma*B+z)).root()-px*B

    def d_floor(t):
        return qpoint[1]+q[0]*t-(1-sq(qpoint[0]+half-q[1]*t)).root()

    def state(B):
        t_max = T(B)
        dB = d_floor(t_max)
        speed=lower(iv("2.83"),(r/3-dB)/((r/3+a)*(2*a-B-dB))-iv(".016"))
        pb = speed*(a-T(B,iv(".20")*e)+A*(a-B))-iv(".791")*sq(speed)*e
        tau = lower(iv(".19"), pb-iv(".001"))
        K = S*(a-B)-a+T(B,iv(".84")*e)
        den = 2*a-2*B-dB
        tail = (K-G*dB)/den
        h = (tau-iv(".0012"))/upper(tail, (tau-iv(".0012"))/iv(".394"))
        return tau, h, G*(2*a-2*B)-K, speed, pb

    def f_right(B, d, C):
        lam = B/e
        D0 = 2*a-B-C-d
        ratio = (half+(d+a-C)/(2*r))/D0
        speed=iv(0)
        for x,depth,slope in nodes:
            speed=upper(speed,(depth+(slope-lam)*x)/(1+ratio*x))
        return speed

    actual=iv(0)
    for index,(x,left_height,left_slope,right_height,right_slope) in enumerate(joins,1):
        actual+=e*(left_slope-right_slope)*((1+sq(x)).root()-1-(left_height+right_height)*e/2)
        check("actual cap junction "+str(index),x)
    check("actual cap area change",actual)
    check("defect-based t max", T(reach), 0, ".092")
    check("derivative of T(B,z) on B <= reach, z <= e",
          gamma/(2*(gamma*reach+e)).root()-px, 0)
    check("d floor monotonicity", qpoint[0]+half-q[1]*T(reach)-q[0], 0)
    check("d lower", d_floor(T(reach)), "-.100")
    check("reflected E recession", dot((-sy(p)[0],-sy(p)[1]), qpoint)-half-iv(".065")*T(reach), ".00112")
    check("full denominator", 2*a-d0-3*reach, ".075")
    check("D derivative", -Dprime(span(".1145", ".12532")), 0, 1)
    check("S-G", S-G, 0)
    check("S_o when t <= .001", S0+S*d_floor(iv(".001"))-iv(".001"), ".0011")
    check("S_o when d >= .038", S0+S*iv(".038")-T(reach), ".0011")
    check("S_o when B <= 2e", S0+S*d_floor(T(2*e))-T(2*e), ".0011")
    check("angular error test threshold", iv(".791")*e/iv(".075"), 0, ".0011")
    w0 = 1/(2*a-2*reach-iv(".038"))
    wr = iv(".394")*w0
    # The low-d price for the five-piece speed is checked in ordinary74.
    check("reversed speed", wr, 0, "2.1")
    check("reversed directional tail error", iv(".791")*sq(wr), 0, 4)
    check("tail when sigma exceeds .84 e",
          iv("2.1")*(S*a+iv(".100")*G+(half-half*q[0])/q[1])+4*e, 0, ".75")
    check("original ratio N1/Delta", (half+(iv("-.100")+a)/(2*r))/(2*a+iv(".100")), "1.46")


    # Use a conservative projection remainder for the actual q support point.
    # The turned p direction has a smaller projection of the recentering box.
    rec = iv(".25")+(r/3)*14*e/6
    check("original directional error ceiling",
          rec*(q[0]+q[1]*(1+half)/r)+(half+gamma*reach)/2+iv(".58")*14*e/6, 0, ".695")
    check("reversed directional error ceiling",
          rec*(p[0]+p[1]/(2*r)-p[1]/r)+half/2+iv(".58")*14*e/6, 0, ".541")

    for i in range(2, int(F(early))):
        B = e*span(i,i+1)
        tau, h, dh, speed, pb = state(B)
        require(tau.l>iv(".109").h and h.l>iv(".21").h and dh.l>0,
                ("variable transfer velocity", i, tau.rep(), h.rep(), dh.rep()))
        route_tops.append((tau,h,dh))
    check("tau minimum", min((x[0] for x in route_tops), key=lambda z:z.l), ".109")
    check("h minimum", min((x[1] for x in route_tops), key=lambda z:z.l), ".21")
    check("tail derivative numerator minimum", min((x[2] for x in route_tops), key=lambda z:z.l), 0)

    todo = [(2*F(step), F(early)*F(step), F(".001"), F(".092"), 0)]
    examined = accepted = rejected_by_pair = 0
    margin = iv(1)
    while todo:
        blo,bhi,tlo,thi,depth = todo.pop()
        B,t = span(blo,bhi),span(tlo,thi)
        max_sigma = (gamma*B-sq(t+px*B)/2)/e
        if max_sigma.h < 0:
            rejected_by_pair += 1
            continue
        examined += 1
        d = d_floor(t)
        tau,h,dh,speed,pb = state(B)
        delta = 2*a-B-d
        So = S0+S*d-t
        Sr = So+G*delta
        f = f_right(B,d,iv(0))
        # First-order terms are minimized at C=0 and d=d_floor(t),
        # while the quadratic losses below allow the full angular ranges.
        den_min=2*a-2*B-iv(".038")
        loss = lower(max_sigma, pos(-So)*f/delta+iv(".695")*e*sq(f/den_min))
        recov = h*Sr/delta+e*(iv(cpad)-iv(".541")*sq(h/den_min))
        gap = recov-loss
        if dh.l > 0 and Sr.l > 0 and h.l > 0 and gap.l > 0:
            accepted += 1
            margin = lower(margin, gap)
            continue
        require(depth<24, ("unresolved E/C transfer", str(blo), str(bhi), str(tlo), str(thi), gap.rep()))
        if (bhi-blo)*9>thi-tlo:
            mid=(blo+bhi)/2
            todo.extend(((blo,mid,tlo,thi,depth+1),(mid,bhi,tlo,thi,depth+1)))
        else:
            mid=(tlo+thi)/2
            todo.extend(((blo,bhi,tlo,mid,depth+1),(blo,bhi,mid,thi,depth+1)))
    check("strict E/C transfer margin", margin, 0)
    return dict(status="PASS", step=step, parameters=[early,middle_depth,middle_slope,clipdepth,clipslope],cpad=cpad,
                examined=examined, accepted=accepted, excluded_by_pair=rejected_by_pair, checks=checks)


if __name__ == "__main__":
    print(json.dumps(verify(*sys.argv[1:]), indent=2))
