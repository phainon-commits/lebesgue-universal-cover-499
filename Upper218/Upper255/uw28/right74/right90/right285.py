"""Projected support profile e=0.000285, right-hand ordinary and exceptional poses.
Formulas from CROSS87 / JOIN93. This file is independent of the left-hand pricing.
"""
import json
import os
import sys
from fractions import Fraction as F
from pathlib import Path

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"cross87"))
from design87 import (D,Dprime,I,N,add,dot,half,iv,lower,middle,pos,r,require,
                      rot,span,sq,sy,upper,k,w,intersections,Design)
from top44 import turn,v,j

PROFILE=[["0","51"],["0.194","29.24"],["0.236","24.93"],["0.292","20.77"],["0.356","17.49"],["0.414","15.06"],["0.455","13.83"],["0.77","7.42"],["0.99052","3.35"],["0.99685","3.25"]]
E=".000285"
RESERVE="2.62"
MAXCELLS=50000

def stop():
    tag=os.getenv("RESEARCH_GUARD_STOP_FILE")
    if tag and Path(tag).is_file():
        raise SystemExit(76)


class Design285(Design):
    def __init__(self,changed=None):
        super().__init__("156")
        self.step=E
        self.limit="51"
        self.hs=".38862"
        self.rotation=".39282"
        self.parts=[row[:] for row in PROFILE]
        self.bands=[["0",".005",self.hs],[".005",".0075",".27"],
                    [".0075",".0108",".165"],[".0108",".014535",".13"]]
        if changed:
            self.__dict__.update(changed)
            self.bands[0][2]=self.hs
        self.nodes=[(x,h,m)for x,h,m,_,_ in self.joins()]+[
            (iv(".157")/(1-sq(iv(".157"))).root(),*self.pieces()[-1])]

    def points(self):
        return self.nodes

def simple(c):
    e,R=iv(c.step),iv(c.limit)
    reach=R*e
    S0=middle()
    a,p,q=(S0[key] for key in ("a","p","q"))
    Da=D(a)
    gamma=-p[1]
    X=1/(a+r/3)
    H=(r/3-a)*X
    S,G=q[0]+q[1]/(2*r),q[1]/r
    P=add(N(a),q)
    dL=iv("-.109")
    checks={}

    def ck(name,y,lo=None,hi=None):
        if lo is not None:
            require(iv(lo).h<y.l,(name,lo,y.rep()))
        if hi is not None:
            require(y.h<iv(hi).l,(name,hi,y.rep()))
        checks[name]=y.rep()

    # K contains v/2+b j and its opposite-hand analogue.
    # A simultaneous support comparison controls h(-A), and hence also h(A).
    A=sy(turn(v,q))
    end=a-reach
    x=iv(".25")-r*end
    y=r/2+end/2
    s=(1-sq(x)).root()
    ck("contact x",x,0,1)
    ck("contact cosine",s,0,1)
    ck("common directional derivative",s/2-x*r,0)
    ck("left normal coefficient",(A[1]/s+A[0]/x)/2,0)
    ck("right normal coefficient",(A[1]/s-A[0]/x)/2,0)
    ck("forced A excess",half-A[1]*(s-y),iv(2)*e)
    ck("static reflected right gap",a+dL-reach,0)
    ck("static mirror right gap",2*a-2*reach,0)
    ck("raised fallback upper centre",iv(c.split)+(iv("3.2")+iv("2.65"))*e,None,a)
    ck("original tangent",2*a-iv(".108")-9*e,".14")
    ck("original upper +u",a+dL-(9+iv("7.75"))*e,0)
    ck("original recentering norm",(sq(Da+reach)+sq((2*a-dL)/(2*r))).root(),0,".27")
    ck("original motion",iv(".85")*iv("7.75")+iv(".791")*sq(iv("7.75"))*e,0,9)
    ck("original upper VP speed",Da-a-iv(".00076")-iv("10.5")*e,0)
    ck("original upper Gamma",(iv(".1417")-a-iv(".00076"))*iv(".045")-iv(".000009")-2*e,0)

    den=2*a-Da-3*reach
    ck("ordinary maximum rate",1/den,0,17)
    n2=half+(2*(Da+reach)-(a-reach))/(2*r)
    first=iv(".00118")
    ck("simple defect initial",e*iv(c.hs)*n2/den,0,first)
    n2ref=half+(2*(Da+first)-(a-first))/(2*r)
    ck("simple defect effective",e*iv(c.hs)*n2ref/(2*a-Da-reach-2*first),0,".00075")
    bell=iv(".00075")
    dH=Da+bell
    basic=2*a-bell-reach
    ratio=iv(c.rotation)
    boost=iv(c.boost)
    ck("boosted speed",iv(c.hs)+boost*e,None,ratio)
    Wneg=max([iv("2.65")]+[(iv(h)+boost*e)/(2*a-bell-iv(last)-dH)
                           for _,last,h in c.bands],key=lambda z:z.h)
    ck("simple angle cap",Wneg,0,"3.84")
    ck("simple price",iv(".791")*sq(Wneg),0,14)
    Aneg=(sq(a)+sq((a-2*dL)/(2*r))).root()
    ck("simple total displacement",(Aneg+iv(".58"))*Wneg+14*e,0,"3.2")
    ck("simple true +u",a-reach-(iv("3.2")+Wneg)*e,".108")
    ck("simple right j",2*a-reach-iv("3.2")*e,".23")
    ck("simple right v",iv(".13")-14*e,0)
    Klarge=S*a+(half-half*q[0])/q[1]
    ck("simple E positive derivative",Klarge-G*basic,0)
    ck("simple E charge",ratio*(Klarge-G*dH)/(basic-dH)+14*e,0,1)

    for i,(_,last,hs) in enumerate(c.bands):
        cap=iv(last)
        h=iv(hs)+boost*e
        K=2*a-bell-cap
        W=h/(K-dH)
        ck("simple tilt monotonicity "+str(i),half-(a-bell+K)/(2*r),0)
        spare=(H-h)/e-iv(".751")*sq(W)-X*W*(half-(a-bell+dH)/(2*r))-iv("3.13")
        ck("simple tilt "+str(i),spare,0)
        for index,d in enumerate((dL,dH)):
            gain=boost*iv(".47")*(half+(2*d-a)/(2*r))*(K-d)-iv(".545")*sq(h)
            ck(f"simple C gain {i} {index}",gain,0)

    def T(B):
        return (2*gamma*B).root()-p[0]*B

    def recession(B):
        return dot((-sy(p)[0],-sy(p)[1]),P)-half-iv(".064897")*T(B)

    ck("unmoved E minus recession",recession(reach),0)
    ck("recession coefficient",p[0]*q[1]-gamma*q[0],0,".064897")
    # Use the same opposite-hand q support for its position and speed.
    # For 0<=theta<=alpha, the coefficient of t is dx-theta*dy>0.
    dx=p[0]*q[1]-gamma*q[0]
    dy=p[0]*q[0]+gamma*q[1]
    ck("t endpoint",dx-iv(".00222")*dy,0)
    ck("positive q cosine",dy,0)
    ck("p speed coefficient",p[0]-gamma/(2*r),0)
    ck("actual tilt cross",iv(".25010")+iv(".5002")+X*e*iv(".791"),0,".751")
    ck("11 rate recenter",iv(".25")+iv(".159")*11*e/6,0,".25010")
    ck("upper threshold admission",iv(RESERVE)*e,0,".00076")
    small=iv(".0115")
    ck("large defect class",reach-small,0)
    # The denominator is bounded below by den even in the low-d branch.
    guard=e*iv(".751")/sq(den)
    f=guard
    for x,height,slope in c.points():
        f=upper(f,height+(slope-small/e)*x+guard)
    ck("large defects angle",e*f/den,0,".00072")
    for label,top,ang in [("small",small,".00222"),("large",reach,".00072")]:
        ts=T(top)
        rate=(gamma*P[0]-p[0]*P[1]-dy*ts+(p[0]-gamma/(2*r))*iv(".159")+gamma*a/r)
        ck(label+" defects C rate",rate,0)
        z=iv(ang)
        ck(label+" defects C spare",recession(top)/2-rate*z-iv(".791")*sq(z),0)
    return dict(status="PASS",cells=2,checks=checks)




def transfer(c,scalar=False):
    geo=middle()
    a,p,q=(geo[name] for name in ("a","p","q"))
    e=iv(c.step)
    reach=iv(c.limit)*e
    gamma,px=-p[1],p[0]
    Q=add(N(a),q)
    S,G=q[0]+q[1]/(2*r),q[1]/r
    So=dot(q,add((iv(0),-a/r),rot(Q)))
    X=1/(a+r/3)
    H=(r/3-a)*X
    split=iv(c.split)
    U=iv(".696")
    R=iv(".541")
    checks={}

    def check(label,value,lo=None,hi=None):
        if lo is not None:
            require(iv(lo).h<value.l,(label,value.rep(),lo))
        if hi is not None:
            require(value.h<iv(hi).l,(label,value.rep(),hi))
        checks[label]=value.rep()

    def T(B):
        if B.l==B.h==0:return iv(0)
        return (2*gamma*B).root()-px*B

    def floor(t):
        return Q[1]+q[0]*t-(1-sq(Q[0]+half-q[1]*t)).root()

    def h(C):
        return H+X*C-e*iv(c.debit)

    def slope(C):
        z=Q[0]+half-q[1]*T(C)
        return (q[1]*z/(1-sq(z)).root()-q[0])*(gamma/(2*gamma*C).root()-px)

    def SR(C):
        return So+(S-G)*floor(T(C))+G*(2*a-C)-T(C)

    check("T derivative",gamma/(2*gamma*reach).root()-px,0)
    check("T at reach",T(reach),0,".108")
    check("floor monotonicity",Q[0]+half-q[1]*T(reach)-q[0],0)
    check("lower d",floor(T(reach)),"-.109")
    check("upper d",D(a)+reach,None,".159")
    check("D derivative",-Dprime(span(".1097",".12532")),0,1)
    check("denominator",2*a-D(a)-3*reach,".061")
    check("S-G",S-G,0)
    check("original low tangent",So+S*floor(iv(".001"))-iv(".001"),".0016")
    check("original high d",So+S*split-T(reach),".0016")
    check("original small defects",So+S*iv(".024")-T(2*e),".0016")
    check("original failed direction",U*e*iv("7.75"),0,".0016")
    check("minimum S_R",SR(reach),".025")
    check("slope lower bound",slope(reach),"1.59")
    cut=iv(".008")
    check("first slope product",h(iv(0))*(S-G)*slope(cut)-X*SR(iv(0)),0)
    check("last slope product",h(iv(0))*(S-G)*slope(reach)-X*SR(cut),0)
    check("first angular ratio",(half+(iv("-.109")+a)/(2*r))/(2*a+iv(".109")),1)
    check("minimum h",h(iv(0)),".3909")
    check("maximum h",h(reach),0,".432")
    wr=h(reach)/(2*a-2*reach-split)
    check("reversed speed",wr,0,"2.65")
    check("reversed tilt",iv(c.debit)-iv(".751")*sq(wr)-X*wr*(half+iv(".109")/(2*r))-sq(X)/2,0)
    check("reversed directional tail error",iv(".791")*sq(wr),0,6)
    check("reversed E displacement",wr*(S*a+iv(".109")*G+(half-half*q[0])/q[1])+6*e,0,"1.1")

    rec=iv(".25")+iv(".159")*11*e/6
    check("original directional ceiling",rec*(q[0]+q[1]*(1+half)/r)+(half+gamma*reach)/2+
                                         iv(".58")*11*e/6,0,U)
    check("reversed directional ceiling",rec*(p[0]+p[1]/(2*r)-p[1]/r)+half/2+
                                         iv(".58")*11*e/6,0,R)

    if scalar:
        return checks
    points=c.points()
    todo=[(2*F(c.step),F(c.limit)*F(c.step),0)]
    count=depth=0
    margin=iv(1)
    while todo:
        stop()
        require(count<MAXCELLS,"transfer cap")
        lo,hi,level=todo.pop()
        B=span(lo,hi)
        t=T(B)
        d=floor(t)
        den=2*a-2*B-d
        sr=So+(S-G)*d+G*(2*a-B)-t
        so=So+S*d+G*B-t
        common=2*a-2*B-split
        n1=half+(d+a-B)/(2*r)
        eps=c.low_price(a,B)
        f=eps
        for x,height,k0 in points:
            f=upper(f,(height+(k0-B/e)*x+eps)/(1+x*n1/den))
        gap=(h(B)*sr-f*pos(-so))/den-e*(R*sq(h(B))+U*sq(f))/sq(common)
        if gap.l>0:
            count+=1
            depth=max(depth,level)
            margin=lower(margin,gap)
            continue
        require(level<25,("transfer test",str(lo),str(hi),gap.rep()))
        mid=(lo+hi)/2
        todo.extend(((lo,mid,level+1),(mid,hi,level+1)))
    return dict(status="PASS",pieces=c.parts,checks=checks,accepted=count,max_depth=depth,gap=margin.rep())



def positive(x):
    return I(max(0,x.l),max(0,x.h))


def small(c,scalar=False):
    taper,step,rightpad,vshift,cpad=c.taper,c.step,c.pad,c.vshift,"0"
    late_sine=".0116"
    vbase,three,rotate="0",True,c.rotation
    intercept,rate=c.parts[-1]
    S=middle()
    a,p,q=(S[key] for key in ("a","p","q"))
    e=iv(step)
    x=1/(r/3+a)
    H=(r/3-a)*x
    gamma,p1=-p[1],p[0]
    G=q[1]/r
    S_d=q[0]+q[1]/(2*r)
    Pq=add(N(a),q)
    S_zero=dot(q,add((iv(0),-a/r),rot(Pq)))
    A1=-iv(rate)
    excess=iv(intercept)-1
    require(iv("-.01").h<=excess.l and excess.h<iv(".01").l,"admissible upper constant")
    eta_pad=iv(taper)
    pad=iv(vbase)+eta_pad
    shift=2*e if vshift is None else iv(vshift)
    require(shift.l>=(2*e).l,"minimum extra affine shift")
    x_tilt=x*(1+eta_pad*e)
    B_lim=2*e
    C_lim=2*e if three else iv(".007153")
    d_hi=iv(".024" if three else ".0207")
    g_cut=iv(".413" if three else ".415")
    tau_angle=iv(c.hs)
    backup=iv(rotate) if three else H
    s_low=iv(".987")
    l_hi=iv(".157")
    findings={}

    def ck(label,y,lo=None,hi=None):
        if lo is not None:
            require(iv(lo).h < y.l,(label,y.rep(),lo))
        if hi is not None:
            require(y.h < iv(hi).l,(label,y.rep(),hi))
        findings[label]=y.rep()

    def d_floor(t,sigma=0):
        horizontal=Pq[0]+half-q[1]*t+q[0]*sigma
        return Pq[1]+q[0]*t+q[1]*sigma-(1-sq(horizontal)).root()

    def m10(d):
        return (half+(d+a)/(2*r))/(2*a-d)

    def T0(d):
        return tau_angle*(half+(2*d-a)/(2*r))/(2*a-d)

    W=(1+60*e)/(2*a-B_lim-C_lim-d_hi)
    W_back=backup/(2*a-B_lim-C_lim-d_hi)
    correction_j=iv(".25010")/r-(a-B_lim)*(half-sq(e*W)/24)+e*W/12
    ck("j component of transported N remainder",correction_j,0,".227")
    ck("exceptional angular rate ceiling",W,4,"4.52")
    debit=iv("14.3")
    W_lower=(1-x*B_lim-debit*e)/(2*a-d_floor(iv(".0228")))
    ck("initial speed lower bound",W_lower,3)
    W0=1/(2*a-B_lim-C_lim-d_hi)
    ck("admission at f=xi-14.3e",
       debit+pad+x_tilt*W_lower*g_cut-(iv(".751")*sq(W0)+sq(x_tilt)/2),0)
    ck("turned speed bound", (backup+x*C_lim)/(2*a-B_lim-C_lim-d_hi),0,2)
    ck("point-angle lower guard",iv(late_sine if three else ".014659")-e*x_tilt,0)
    ck("n1 global upper bound",half+(d_hi+a)/(2*r),0,".587" if three else ".585")
    ck("true sigma leverage lower factor",1-half-(d_hi+a)/(2*r)-sq(e*W)/6,g_cut)
    if not three:
        ck("exceptional d upper at threshold",m10(d_hi)+T0(d_hi)+A1,"-.00000001",".00000001")
        ck("d at exceptional t threshold",d_floor(iv(".00020")),d_hi)
    ck("eta at B = 2 e",(2*gamma*B_lim).root()-p1*B_lim,0,".0228")
    ck("all small parameter S lower",
       S_zero+S_d*d_floor(iv(".00020"))-iv(".00020"),".001")
    ck("small original E debit",iv(".696")*iv("4.52")*e,0,".001")
    ck("early simple-turn coverage below B cutoff",T0(d_floor(iv(".0228"))),".52")
    if vshift is not None:
        # j speed times |omega| is increasing in d on this branch.
        ck("turn affordability monotonicity",half-(3*a)/(2*r),0)
        tilt_rate=x_tilt*W_back*(half-(a-B_lim+d_hi)/(2*r))
        ck("right backup affine v budget",(H-backup)/e+iv(".52")*x+iv(vbase)+eta_pad*(H+x*shift)
           -iv(".751")*sq(W_back)-tilt_rate-sq(x_tilt)/2,0)
    ck("old low normal row holds below the protected belt",
       2+(r/3-1/(2*r))*x+28*e,0)
    ck("new low normal row holds below the protected belt",
       2+(r/3-1/(2*r))*x+e*(iv(vbase)+eta_pad*x*(r/3+shift-1/(2*r))),0)
    ck("taper nonnegative inside the protected belt",2-1/r,0)
    ck("maximum area cost for tapered pad", eta_pad*x*sq(2*r/3+shift+2*e)/2,None,
       "12" if vshift is not None else "8.1" if three else "7.3")

    # C passes if its actual excess sigma/e is bounded by this quantity.
    # This lower bound increases with d and C; thus C=B is safe here.
    def C_room(B,t,d):
        delta=2*a-2*B-d
        so=S_zero+S_d*d+G*B-t
        coeff=backup if three else H+x*B
        return coeff*(G+so/delta)+(iv(cpad)-iv(".541")*(sq(W_back) if three else 4))*e


    # Either the backup succeeds, or sigma/e exceeds room_min. Then
    # the positive motion pays its q support even if so_floor < 0.
    t_hi=iv(".0228")
    floor_t=d_floor(t_hi)
    so_floor=S_zero+S_d*floor_t-t_hi
    ck("outer room sign",so_floor,None,0)
    room_min=backup*(G+so_floor/(2*a-4*e-d_hi))-iv(".541")*sq(W_back)*e
    ck("outer room",room_min,0)
    ck("outer backup to positive",room_min+W*so_floor-iv(".696")*e*sq(W),0)

    l_lo=iv(".0116")
    xlo=l_lo/(1-sq(l_lo)).root()
    xhi=l_hi/(1-sq(l_hi)).root()
    pieces=c.pieces()[-3:]
    # Only an upper bound is needed; ignore all early pieces.
    hbase,mbase=pieces[0]
    joins=intersections(pieces,xhi,require)
    require(xlo.h<joins[0][0].l,"early normal interval")
    xs=[xlo]+[record[0] for record in joins]+[xhi]
    sc=[1/(1+sq(x)).root() for x in xs]
    ll=[x*s for x,s in zip(xs,sc)]

    def cap_margin(B,d,n_ratio,lam):
        f_min=1-x*B
        w_min=(f_min-debit*e)/(2*a-d)
        cen=sq(x_tilt)/2+sq(W)/2
        slope_j=iv(".227")*sq(W)*e
        rc=iv(rightpad)
        results=[]
        for i,(height,slope) in enumerate(pieces):
            b=lam+(f_min-debit*e)*n_ratio-slope
            cases=((f_min-height+e*(pad+x_tilt*w_min*g_cut),b-slope_j,e*(rc-cen)),
                   (f_min+60*e-height,b+debit*e*n_ratio,e*(rc-iv(".791")*sq(W))))
            for A,B0,C0 in cases:
                if (A.l>=0 or B0.l>=0 or (B0-A*xs[i]).l>=0 or (B0-A*xs[i+1]).h<=0):
                    for j0 in (i,i+1):
                        results.append(A*sc[j0]+B0*ll[j0]+C0)
                else:
                    results.append(A*I(sc[i+1].l,sc[i].h)+B0*I(ll[i].l,ll[i+1].h)+C0)
        return min(results,key=lambda item:item.l)

    ck("leading two pieces imply inward motion",((1-x*B_lim-hbase-debit*e)*iv(".9999")-mbase*l_lo
        -iv(".791")*e*sq(W)),0)
    ck("support sign for saturating rows",l_lo-e*x_tilt,0)
    ck("early cosine",1-sq(l_lo)-sq(iv(".9999")),0)
    if three:
        d_test=d_floor(iv(".00020"))
        n_ratio=(half+(d_test+a-B_lim)/(2*r))/(2*a-d_test)
        ck("low t exposed row margin",cap_margin(B_lim,d_test,n_ratio,T0(d_test)),0)
    if scalar:
        return findings
    todo=[(F(step)/10,2*F(step),F(".00020"),F(".0228"),0)]
    seen=turned=original=0
    margin=None
    while todo:
        stop()
        require(seen<MAXCELLS,"small cap")
        blo,bhi,tlo,thi,depth=todo.pop()
        B,t=span(blo,bhi),span(tlo,thi)
        lam=B/e
        sigma_max=gamma*B-sq(t+p1*B)/2
        if sigma_max.h<=0:
            continue
        d=d_floor(t)
        if d.l>d_hi.h or (T0(d)-lam).l>=0 or (not three and (m10(d)+lam+A1).l>=0):
            continue
        seen+=1
        for unused in range(2):
            room=C_room(B,t,d)
            if sigma_max.h<=(e*room).l:
                turned+=1
                break
            sigma_low=I((e*room).l,(e*room).l)
            d=d_floor(t,sigma_low)
        else:
            if d.l>d_hi.h or (not three and (m10(d)+lam+A1).l>=0):
                continue
            n_ratio=(half+(d+a-B)/(2*r))/(2*a-2*B-d)
            sat=cap_margin(B,d,n_ratio,lam)
            if sat.l>0:
                original+=1
                margin=sat if margin is None else min(margin,sat,key=lambda item:item.l)
                continue
            require(depth<29,("unresolved simultaneous bound",str(blo),str(bhi),str(tlo),str(thi),sat.rep()))
            if (bhi-blo)*75>thi-tlo:
                mid=(blo+bhi)/2
                todo.extend(((blo,mid,tlo,thi,depth+1),(mid,bhi,tlo,thi,depth+1)))
            else:
                mid=(tlo+thi)/2
                todo.extend(((blo,bhi,tlo,mid,depth+1),(blo,bhi,mid,thi,depth+1)))
    require(margin is not None and turned>0,"test both final branches")
    ck("saturating original route minimum margin",margin,0)
    return dict(status="PASS",step=step,taper=taper,three=bool(three),rightpad=rightpad,vbase=vbase,
                vshift=vshift,cpad=cpad,rotate=rotate,intercept=intercept,rate=rate,effective_minus_v_pad=pad.rep(),pieces=c.parts,
                tested=seen,C_fallback=turned,original_fallback=original,checks=findings)



def ordinary(c,scalar=False):
    step,limit=c.step,c.limit
    rightpad,taper,vshift,vbase,rounds=c.pad,c.taper,c.vshift,"0",1
    G = middle()
    a,n,p,q = (G[key] for key in ("a","n","p","q"))
    e=iv(step)
    R=iv(limit)
    reach=e*R
    Da=D(a)
    A2=iv(RESERVE)
    nodes=c.points()
    angular_cost=iv(".5002")+iv(".25")+11*e*(a+iv(".16")/2)/6
    require(angular_cost.h<iv(".751").l,"projected right remainder")
    require((iv(".16")*(1-sq(iv(".157"))).root()).l>iv(".157").h,"right tangent")
    require(F(rightpad)==0,"right pad")
    ub=iv(".38")*sq(iv("7.75"))
    require((A2-e*ub).l>iv("2.61").h,"upper chord budget")
    require((Da+reach).h<iv(".159").l,"ordinary domain cap")
    require((e*iv(".87")+iv(".38")*sq(iv("2.83")*e)).h<(e*iv(".88")).l,"reflected c'")
    require((iv("7.75")*e).h<iv(".00222").l,"positive rotation small")
    require((iv(".25010")*iv("1.5")/r-(a-reach)*(half-sq(11*e)/24)).h<iv(".38").l,
            "CLIP64 with increased reach")
    denominator=2*a-Da-3*reach
    n2max=half+(2*(Da+reach)-a+reach)/(2*r)
    require((e*(n2max/sq(denominator)+1/(2*r*denominator))).h<iv(1).l,
            "upper-centre monotonicity")
    if scalar:
        return dict(charged=A2.rep(),coarse=(A2-e*ub).rep())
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
            eps=c.low_price(a,B) if not wide else e*pos(iv(".751")*sq(W*bound)-iv(rightpad))
            f=eps
            for x,pad,slope_at in nodes:
                f=upper(f,(pad+(slope_at-lam)*x+eps)/(1+ratio*x))
            return f
        f0=at_speed(iv(1))
        if f0.h>iv(1).l:
            return f0,W
        cap=I(f0.h,f0.h)
        f=at_speed(cap)
        return f,W*cap

    todo=[]
    for lo,hi,h_simple in c.bands:
        lo,hi=F(lo),min(F(hi),F(step)*F(limit))
        if lo>=hi:
            continue
        todo.extend(((lo,hi,F(c.split),F(".159"),0,True,h_simple),
                     (max(lo,2*F(step)),hi,F("-.109"),F(c.split),0,False,h_simple)))
    todo.append((F(0),2*F(step),F(".024"),F(c.split),0,False,c.hs))
    good=skipped=signed_boxes=0
    min_signed=iv(1)
    min_v=min_u=min_one=iv(1)
    while todo:
        stop()
        require(good+skipped<MAXCELLS,"ordinary cap")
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
            xprime=(1+iv(taper)*e)/(a+r/3)
            quadratic=pos(iv(".751")*sq(W)-xprime*W*(half-(d+a)/(2*r)))
            f_v=1-B/(a+r/3)-e*pos(quadratic+sq(xprime)/2-vpad)
            U=A2-e*iv(".38")*sq(W)
            f_U=(U+M/e)*(2*a-B-M-d)/(half+(2*d-a+M)/(2*r))
            v_gap=f_v-f
            u_gap=f_U-f
            one_gap=1-f
            use_signed=False
            if wide and u_gap.l<=0 and v_gap.l>0 and one_gap.l>0:
                # W is an upper bound for the angular speed on the whole
                # current box, independent of the actual C. Use its upper
                # endpoint as a constant in the monotonicity lemma.
                Wmax=I(W.h,W.h)
                U0=A2
                if Wmax.h<iv("7.75").l and (M+e*U0-iv(".622")*e*Wmax).l>0:
                    u_gap=iv(1)
                    use_signed=True
                elif Wmax.h<iv("7.75").l:
                    cM=a-M
                    dstar=lower(D(cM),d+e*Wmax/iv("1.999"))
                    K=half+(2*dstar-cM)/(2*r)
                    Q=cM+iv(".75")/r
                    dM=2*a-B-M-dstar
                    nM=half+(dstar+cM)/(2*r)
                    speed=(U0+M/e)/K
                    gap=iv(1)
                    for x,height,slope_at in nodes:
                        coeff=dM+x*nM
                        credit=half+x*(a-B)+coeff*Q/K
                        candidate=(B/e-slope_at)*x+coeff*speed+e*credit*sq(speed)/2-height
                        gap=lower(gap,candidate)
                    if gap.l>0:
                        min_signed=lower(min_signed,gap)
                        u_gap=gap
                        use_signed=True
            if v_gap.l>0 and u_gap.l>0 and one_gap.l>0 and W.h<iv("7.75").l:
                signed_boxes+=int(use_signed)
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
                signed_boxes=signed_boxes,signed_minimum=min_signed.rep(),
                rightpad=rightpad,taper=taper,step=step,pieces=c.parts,contact=RESERVE,
                vbase=vbase,vshift=vshift,strengthening=rounds,
                right_error=angular_cost.rep(),
                v=min_v.rep(),u=min_u.rep(),one=min_one.rep())




def compare(c):
    d=Design("156")
    d.parts[-3:-2]=[[".850","9.0579214"],[".8754","7.483"],[".900","6.4971128"]]
    require(c.pieces()[0][0].l==c.pieces()[0][0].h==0 and c.pieces()[0][1].h==iv(51).l,"first piece")
    for H,P in (("0","51"),("0.194","29.24"),("0.236","24.93"),("0.292","20.77"),("0.356","17.49"),("0.414","15.06"),("0.455","13.83"),("0.77","7.42"),("0.99052","3.35"),("0.99685","3.25")):
        require(any(F(h)<=F(H) and F(p)<=F(P) for h,p in c.parts),"left slope envelope")
    gaps=[]
    for x,h,p in c.points():
        gap=min(((H-h)+(P-p)*x for H,P in d.pieces()),key=lambda y:y.l)
        require(gap.l>0,"price comparison")
        gaps.append(gap.rep())
    return gaps


def main(scalar=False):
    c=Design285()
    checks=dict(compare=compare(c),simple=simple(c),ordinary=ordinary(c,scalar),
                 transfer=transfer(c,scalar),small=small(c,scalar))
    bad=[]
    for fn,options,want in [
        (compare,dict(parts=[*PROFILE[:-1],[".9984","3.25"]]),"left slope envelope"),
        (simple,dict(limit="55"),"forced A excess"),
        (simple,dict(hs=".3895"),"simple tilt 0"),
        (simple,dict(boost=".01"),"simple C gain 0 0"),
        (transfer,dict(debit="10"),"reversed tilt"),
        (transfer,dict(limit="55.1"),"slope lower bound"),
        (small,dict(rotation=".39403"),"right backup affine v budget"),
        (ordinary,dict(pad="1"),"right pad"),
        (ordinary,dict(step=".00033"),"ordinary domain cap")]:
        stop()
        try:
            test=Design285(options)
            if fn in (simple,compare):
                fn(test)
            else:
                fn(test,True)
        except ValueError as err:
            issue=err.args[0]
            if type(issue)is tuple:
                issue=issue[0]
            require(issue==want,(fn.__name__,issue,want))
            bad.append([options,want])
        else:
            raise ValueError(("not rejected",options))
    return dict(status="SCALAR" if scalar else "PASS",step=E,pieces=c.parts,
                contact=RESERVE,checks=checks,rejected=bad)


if __name__=="__main__":
    require(sys.argv[1:] in ([],["--scalar"]),"arguments")
    print(json.dumps(main(bool(sys.argv[1:])),indent=2))
