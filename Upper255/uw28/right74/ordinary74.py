"""Verify the ordinary right-turn speed interval, including the upper chord."""

from fractions import Fraction as F
import json
from pathlib import Path
import sys

NB = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"angle70"))
sys.path.insert(0, str(NB / "local42" / "top44"))
from top44 import D, I, N, add, dot, half, iv, k, middle, r, require, span, sq, w
from envelope70 import intersections


def upper(x,y):
    return I(max(x.l,y.l),max(x.h,y.h))


def lower(x,y):
    return I(min(x.l,y.l),min(x.h,y.h))


def pos(x):
    return upper(x,iv(0))


def verify(rightpad="19", taper="26", step=".00006", limit="180", depth=".24", slope="90.51", drop=".50", charge=".83", clipdepth=".893", clipslope="7.59", vbase="0", vshift=".001", rounds=1):
    G = middle()
    a,n,p,q = (G[key] for key in ("a","n","p","q"))
    e=iv(step)
    R,rho,alpha=iv(limit),iv(depth),iv(slope)
    reach=e*R
    H=(r/3-a)/(r/3+a)

    Da=D(a)
    A2=3*a/(r*(2*a-Da))+(H-1)/r-iv(drop)
    x3=iv(".157")/(1-sq(iv(".157"))).root()
    pieces=[(iv(0),R),(rho,alpha),(iv(clipdepth),iv(clipslope)),(iv(".9997"),iv("3.374")),(iv("1.002"),iv("3.3031"))]
    nodes=[(x,pc,sl) for x,pc,sl,_,_ in intersections(pieces,x3,require)]
    nodes.append((x3,*pieces[-1]))
    small=lower(iv(".004"),reach)
    low_angle_price=iv(".791")/sq(2*a-2*small-iv(".038"))
    if F(step)*F(limit)>F(".004"):
        fmax=iv(0)
        for x,offset,slope_at in nodes:
            fmax=upper(fmax, offset+(slope_at-small/e)*x)
        low_angle_price=upper(low_angle_price,iv(".791")*sq(fmax/(2*a-2*reach-iv(".038"))))
    require(low_angle_price.h<iv(rightpad).l,("low original angle pad",low_angle_price.rep()))
    g,h,ratio=(G[name] for name in ("g","h","ratio"))
    GT=A2*dot(n,k)
    eta0=(r/3-G['b'])/(r/3+a)
    GU=(-G['rows']['Y_U'][1]*eta0-ratio*g*GT/(g+h)-G['lam']*iv(charge))/(1+ratio*h/(g+h))
    g1=(GT-GU)/(g+h)
    k0=dot(n,k)-e*g1*dot(n,w)
    chord=(sq(g1)/2-g1*A2*dot(n,w))/k0
    ub=iv(".38")*sq(1/(2*a-Da-3*reach))+chord
    require(k0.l>iv(".135").h,"upper chord projection")
    require(ub.h<iv(1010).l and chord.l>0 and (A2-e*ub).l>iv("2.7").h,"upper chord budget")
    require((Da+reach).h<iv(".154").l,"ordinary domain cap")
    require((e*iv(".87")+iv(".38")*sq(iv("2.83")*e)).h<(e*iv(".88")).l,"reflected c'")
    require((14*e).h<iv(".001").l,"positive rotation small")
    require((iv(".25015")*iv("1.5")/r-(a-reach)*(half-sq(14*e)/24)).h<iv(".38").l,
            "CLIP64 with increased reach")
    denominator=2*a-Da-3*reach
    n2max=half+(2*(Da+reach)-a+reach)/(2*r)
    require((e*(n2max/sq(denominator)+1/(2*r*denominator))).h<iv(1).l,
            "upper-centre monotonicity")
    gamma=-p[1]
    Pq=add(N(a),q)

    def lower_d(B):
        B=I(B.h,B.h)
        t=(2*gamma*B).root()-p[0]*B
        return Pq[1]+q[0]*t-(1-sq(Pq[0]+half-q[1]*t)).root()

    def row_f(B,d,M,wide):
        lam=B/e
        DD=2*a-B-M-d
        if DD.l<=0:
            return None
        ratio=(half+(d+a-M)/(2*r))/DD
        W=1/(2*a-2*B-d)
        def at_speed(bound):
            eps=iv(0) if not wide else e*pos(iv(".791")*sq(W*bound)-iv(rightpad))
            f=eps
            for x,pad,slope_at in nodes:
                f=upper(f,(pad+(slope_at-lam)*x+eps*(1+sq(x)).root())/(1+ratio*x))
            return f
        f0=at_speed(iv(1))
        if f0.h>iv(1).l:
            return f0,W
        cap=I(f0.h,f0.h)
        f=at_speed(cap)
        return f,W*cap

    todo=[]
    for lo,hi,h_simple in (("0",".005",".394"),(".005",".0075",".27"),
                          (".0075",str(F(step)*F(limit)),".175")):
        lo,hi=F(lo),min(F(hi),F(step)*F(limit))
        if lo>=hi:
            continue
        todo.extend(((lo,hi,F(".038"),F(".154"),0,True,h_simple),
                     (max(lo,2*F(step)),hi,F("-.103"),F(".038"),0,False,h_simple)))
    todo.append((F(0),2*F(step),F(".024"),F(".038"),0,False,".394"))
    good=skipped=0
    min_v=min_u=min_one=iv(1)
    while todo:
        blo,bhi,dlo,dhi,level,wide,hs=todo.pop()
        B,d=span(blo,bhi),span(dlo,dhi)
        if d.h<lower_d(B).l or (Da+B).h<d.l:
            skipped+=1
            continue
        M=upper(e*iv(hs)*(half+(2*d-a)/(2*r))/(2*a-d),a-D(d))
        if B.h<M.l:
            skipped+=1
            continue
        for _ in range(rounds):
            low=I(M.l,M.l)
            M=upper(M,e*iv(hs)*(half+(2*d-a+low)/(2*r))/(2*a-2*low-d))
            if B.h<M.l:break
        if B.h<M.l:
            skipped+=1
            continue
        B=I(max(B.l,M.l),B.h)
        DD=2*a-2*B-d
        row=row_f(B,d,M,wide) if DD.l>0 else None
        if row is not None:
            f,W=row
            vpad=iv(vbase)+iv(taper)*(1+((2*e if vshift is None else iv(vshift))-B)/(a+r/3))
            f_v=1-B/(a+r/3)-e*pos(iv(".751")*sq(W)+iv("1.24")*W+iv("3.13")-vpad)
            U=A2-e*(iv(".38")*sq(W)+chord)
            f_U=(U+M/e)*(2*a-B-M-d)/(half+(2*d-a+M)/(2*r))
            v_gap=f_v-f
            u_gap=f_U-f
            one_gap=1-f
            if v_gap.l>0 and u_gap.l>0 and one_gap.l>0:
                good+=1
                min_v=lower(min_v,v_gap)
                min_u=lower(min_u,u_gap)
                min_one=lower(min_one,one_gap)
                continue
        require(level<39,("unresolved ordinary turn", str(blo),str(bhi),str(dlo),str(dhi),
                          None if row is None else [v_gap.rep(),u_gap.rep(),one_gap.rep()]))
        if (bhi-blo)*18>dhi-dlo:
            bp=(blo+bhi)/2
            todo.extend(((blo,bp,dlo,dhi,level+1,wide,hs),(bp,bhi,dlo,dhi,level+1,wide,hs)))
        else:
            dp=(dlo+dhi)/2
            todo.extend(((blo,bhi,dlo,dp,level+1,wide,hs),(blo,bhi,dp,dhi,level+1,wide,hs)))
    return dict(status="PASS", accepted=good,excluded=skipped,upper_chord_budget=ub.rep(),
                rightpad=rightpad,taper=taper,step=step,parameters=[limit,depth,slope],drop=drop,charge=charge,
                clip=[clipdepth,clipslope],vbase=vbase,vshift=vshift,strengthening=rounds,
                low_angle_price=low_angle_price.rep(),
                v=min_v.rep(),u=min_u.rep(),one=min_one.rep())


if __name__ == "__main__":
    print(json.dumps(verify(*sys.argv[1:]),indent=2))
