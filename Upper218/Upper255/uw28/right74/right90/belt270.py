"""Optional low-angle supports with the RIGHT270 profile.
One stance must support every retained normal together.
"""
import sys
import json
from pathlib import Path
from fractions import Fraction as F
sys.path.insert(0,str(Path(__file__).resolve().parent))
from right270 import Design270, E, RESERVE, stop
from design87 import D, I, N, half, iv, lower, middle, r, require, sq
from top44 import L, add, sub, dot, rot, mul, det, j, k, v, w

# Interval start, physical centre shift, defect b0, positive speed at d>=.1217.
ROWS=[
    [".0068",".000250",".004707","3.60"],
    [".007",".000274",".004807","3.45"],
    [".008",".000302",".005627","3.00"],
    [".009",".000330",".006457","2.60"],
    [".010",".000358",".007287","2.3"],
    [".011",".000374",".008167","2.05"],
    [".012",".000389",".009057","1.82"],
    [".013",".000410",".009927","1.6"],
    [".014",".000425",".010827","1.4"],
    [".015",".000440",".011727","1.1"],
    [".016",".000455",".012637",".8"],
    [".017",".000480",".013507",".55"],
    [".0185",".000500",".01427",".2"],
]


def verify(rows=ROWS, speed="10.7", middle_speed="6", negative="3.7",
           redirect=".00242", minres=".0000332", cover=".00050", last_speed="2"):
    stop()
    c=Design270()
    require((E,c.step,c.cutoff,c.limit,RESERVE)==
            (".000270",".000270",".0195","53","2.62"),"design")
    require(len(rows)==13 and rows[0][0]==".0068","start")
    require(all(F(la)<F(lb) and F(pa)<F(pb) and F(ba)<F(bb)
                for (la,pa,ba,_),(lb,pb,bb,_) in zip(rows,rows[1:])),"table order")
    require(F(rows[-1][0])<F(c.cutoff) and F(rows[-1][1])<=F(cover)<=F(".00050"),"left limit")
    e=iv(c.step)
    reach=e*iv(c.limit)
    geometry=middle()
    a,p,q,n=[geometry[x] for x in ("a","p","q","n")]
    gamma=-p[1]
    X=1/(a+r/3)
    Da=D(a)
    G=L(Da)
    H=sub(G,(-half,a))
    hk=dot(H,k)
    hj=dot(H,rot(p))
    cmin=Da-iv(cover)
    dmax=iv(".126")
    dmid=iv(".1217")
    U=iv(RESERVE)
    points=c.points()
    W1=iv(speed)
    W2=iv(middle_speed)
    Wy=iv(negative)
    cut=iv(redirect)
    eps=iv(minres)
    checks={}
    def ck(name,x,lo=None,hi=None):
        if lo is not None:require(iv(lo).h<x.l,(name,x.rep(),lo))
        if hi is not None:require(x.h<iv(hi).l,(name,x.rep(),hi))
        checks[name]=x.rep()

    ck("support derivative",gamma,0,".472")
    ck("lower shift",hk,".512")
    ck("offset sign",hj,None,0)
    ck("mixed sign",dot(k,rot(p)),0)
    ck("threshold c",cmin,".14134")
    delta=sub(L(cmin),(-half,dmax))
    ck("d upper via diameter",dot(delta,delta),1)
    ck("vertical monotonicity",-delta[1],0)
    ck("horizontal monotonicity",dot(delta,k),0)
    ck("ordinary d ceiling",dmax-a,0)
    ck("cone interpolation premiss",iv(".527")*(1-sq(iv(".054"))).root()-iv(".85")*iv(".054"),0)
    ck("new right centre G",Da-a-U*e,iv(".00730"))
    ck("VP by actual centre",Da-iv(".1281")-iv(".00730"),0)
    ck("small motion TU",iv(".010")+iv("3.5")*e,0,".017")
    ck("small motion Gamma",iv(".472")*reach+4*e,0,".009")
    ck("reflection safe height",Da-cut-a,0)
    ck("low centre by simple rotation",cut-(iv("3.2")+iv("3.84"))*e-iv(cover),0)
    ck("tight simple d lower",a-iv(".00071")-dmid,0)
    ck("simple c ceiling",Da+iv(".00071"),0,".1432")
    ck("simple mirrored q",dot(q,add((iv(0),-a/r),rot(add(N(a),q))))+
       (q[0]+q[1]/(2*r))*(Da-cut)-iv(".108"),iv(".696")*4*e)
    ck("long positive motion",iv(".85")*W1+iv(".791")*sq(W1)*e,0,"9.15")
    ck("middle positive motion",iv(".85")*W2+iv(".791")*sq(W2)*e,0,"5.2")
    ck("short positive motion",iv(".85")*4+iv(".791")*16*e,0,"3.5")
    ck("negative motion",iv(".85")*iv("3.84")+iv(".791")*sq(iv("3.84"))*e,0,4)
    ck("new centre at d below .08",iv(".08")+(W1+iv("9.15"))*e,None,a)
    ck("new centre at d below .1217",dmid+(W2+iv("5.2"))*e,None,a+e*U)
    ck("new centre at d below .126",dmax+(4+iv("3.5"))*e,None,".1281")
    ck("short upper CLIP64",iv(".25015")*iv("1.5")/r-dmid*(half-sq(4*e)/24),0,".38")
    ck("positive C and GIc margin",iv(".47")*(Da-cut-a)-iv("9.15")*e,0)
    ck("positive +u",Da-cut-(W1+iv("9.15"))*e,0)
    ck("positive norm",sq(iv(".1432"))+sq((2*dmax-iv(".1399"))/(2*r)),0,sq(iv(".27")))
    ck("negative norm",sq(dmax)+sq((2*Da-dmid)/(2*r)),0,sq(iv(".27")))
    ck("negative +u",dmid-(iv("3.84")+4)*e,0)
    ck("negative E and tail",iv(".010")/2-4*e,0)
    ck("negative j",2*a-reach-4*e,reach)
    ck("negative N bound",half+(2*cmin-dmax)/(2*r),".59")
    ck("negative E sign",Da-dmid,0)
    ck("simple angular switch",Da-cut,".1399")
    ck("positive denominator at angle",points[0][0]/e,W1)
    ck("positive cross term",half-(Da+iv(".00071")+dmax)/(2*r),0)

    ck("right reroute premise",Da-cut,".024",".159")
    ck("right reroute tail",2*a-iv(".108")-iv("3.5")*e,".14")
    # Push the original q contact point through the whole positive turn.
    ck("right reroute credit",iv(".00242"),eps)
    ck("actual q derivative",dot(q,add((iv(0),-a/r),rot(add(N(a),q))))+
       (q[0]+q[1]/(2*r))*(Da-cut)-iv(".108")+(q[1]/r)*(a-dmax)-iv(".791")*W1*e,".09")
    ck("positive payment",W1,0,"11")
    ck("negative credit",iv(".010")-4*e,eps)
    ck("negative reuse speed",Wy,0,"3.84")
    ck("negative J supplement",dmax-a,0,".001")
    ck("negative K supplement",iv(".00143")-2*iv(".00071"),0)
    ck("long motion domain",W1*e,0,".0029")
    ck("long motion remainder",iv(".25")+r*W1*e/18,0,".25015")
    ck("last motion domain",iv(last_speed),0,W1)
    ck("medium motion domain",W2,4,W1)
    ck("long center at v",a-reach+iv(".0327")-Da-iv(".751")*e*2,0)
    ck("actual second D",iv(".1281")-dmax,0)
    ck("upper standard gain",iv(".9499")*(e*U+iv(".56")*iv("2.8")*e)
       -iv("1.55")*sq(iv("2.8")*e),".00050")
    ck("upper standard monotone",iv(".9499")*iv(".56")-2*iv("1.55")*30*e,0)
    H0=(r/3-a)*X
    scalar=checks

    def circular(label,L0,L1,P,B):
        # If the defect is below B use the actual G-circle and the
        # motion image of the unit circle with centre N(-B_actual).
        diff=sub(G,N(B-a))
        m0=add(mul(-half,diff),mul((1/dot(diff,diff)-iv(".25")).root(),rot(diff)))
        n0=add(m0,diff)
        ell0=dot(m0,k)
        det0=det(n0,m0)
        ck(label+" ell0",ell0,0,L0)
        ck(label+" cosine",dot(m0,w),".99")
        ck(label+" j",dot(n0,j),".45")
        ck(label+" v",dot(n0,v),".85")
        ck(label+" denominator",det0,".5")
        z=I(L0.l,L1.h)
        m=add(mul((1-sq(z)).root(),w),mul(z,k))
        ck(label+" first coefficient",det(n0,m),0)
        K=2*a-Da-B-iv(".00143")
        J=half+(a+Da+iv(".001"))/(2*r)
        ck(label+" angular factor",J*dot(n0,j)-K*dot(n0,v),0)
        W=iv("3.84")
        price=(W*(J*dot(n0,j)-K*dot(n0,v))+iv(".791")*e*sq(W))/(
            det0*(1-sq(iv(".08"))).root())
        dist=L0-ell0
        ck(label+" price",price,0)
        ck(label+" derivative",dist/e-P-price,0)
        ck(label+" margin",sq(dist)/(2*e)-dist*price-P*L0,0)

    def xturn(label,B,d0,d1,c0,c1,W):
        # With W fixed all positive angular nodes have x/e > 10.7.
        den=a-B+d0-c1
        n1=half+(d0+c0)/(2*r)
        f=W*den
        price=iv(".751")*e*sq(W)
        spare=W*(a-reach+d0-c1)-price
        for x,h0,t in points:
            spare=lower(spare,f+x*(W*n1+B/e-t)-h0-price)
        ck(label+" right margin",spare,0)
        ck(label+" tilt",1-X*reach-W*(a-B+d1-c0)-price-e*sq(X)/2,0)

    panels=[]
    for idx,row in enumerate(rows):
        stop()
        checks={}
        ell,z,B,Wx=[iv(x) for x in row]
        P=z/e
        end=iv(rows[idx+1][0] if idx+1<len(rows) else c.cutoff)
        ck("right threshold",B,0,reach)
        ck("static cone cost",ell-2*P*e,0)
        projection=iv(".49984")+ell*(iv(".527")-iv(".85")*end/(1+(1-sq(end)).root())-
                                            P*e-iv(".528")*(2*P*e/ell).root())-half
        ck("static excess",projection-gamma*B,0)
        ck("static mirror E",projection-eps,0)
        ck("static left threshold",projection,".00242")
        circular("low cone",ell,end,P,B)
        t=hj+(sq(hj)+2*e*P*hk).root()
        ck("C foot parameter",t,0,".0112")
        rad=2*t*gamma-sq(t*gamma)
        ck("C foot monotonicity",gamma*(1-gamma*t)-p[0]*rad.root(),0)
        d0=a+p[0]*t-rad.root()
        ck("d lower by C foot",d0,".0327")
        xturn("long",B,d0,iv(".08"),cmin,Da,W1 if idx+1<len(rows) else iv(last_speed))
        xturn("middle",B,iv(".08"),dmid,cmin,Da,W2)
        ck("positive small rate",Wx,0,4)
        xturn("short",B,dmid,dmax,cmin,Da,Wx)
        threshold=U-Wx*(half+(2*Da-dmid)/(2*r))-iv(".38")*e*sq(Wx)
        ck("fallback lower d",threshold,0)
        tilt=H0+B*X-Wy*(a-B+dmax-cmin)-e*(iv(".751")*sq(Wy)+X*Wy*half+sq(X)/2)
        ck("negative tilt",tilt,0)
        ck("negative v",Wy*(2*a-reach-Da)-iv(".791")*e*sq(Wy),0)
        ck("negative C and GIc",iv(".47")*iv(".59")*Wy-iv(".791")*e*sq(Wy),0)
        margin=(-H[1]*(threshold+Wy*(half+(2*cmin-dmax)/(2*r)))-iv(".791")*e*sq(Wy))/hk
        ck("moved G rate",margin,P)
        if idx==0:
            ck("simple redirect angle",Wx*e,".000426",".0011")
            xturn("simple redirect",B,dmid,a,Da-cut,Da+iv(".00071"),Wx)
            ck("simple redirect U",U-Wx*(half+(2*(Da+iv(".00071"))-dmid)/(2*r))-
               iv(".38")*e*sq(Wx),0)
        panels.append(checks)


    return dict(status="PASS",step=E,rows=rows,checks=scalar,panels=panels)

def main():
    out=verify()
    rejected=[]
    for key,value,want in (
            ("0",".006","start"),("1",".0003","table order"),
            ("cover",".00044","left limit"),("speed","11.7","long positive motion"),
            ("middle_speed","6.2","middle positive motion"),
            ("redirect",".0013","low centre by simple rotation"),
            ("2",".00477","low cone margin"),("3","3.15","short right margin"),
            ("negative","3.9","negative reuse speed"),("negative",".45","moved G rate"),
            ("last_speed","10","long right margin"),
            ("speed","10","long right margin"),("middle_speed","5.42","middle right margin")):
        kwargs={key:value}
        if key.isdigit():
            test=[row.copy() for row in ROWS]
            test[0][int(key)]=value
            kwargs={"rows":test}
        try:
            verify(**kwargs)
        except ValueError as err:
            reason=err.args[0]
            if type(reason) is tuple:
                reason=reason[0]
            require(reason==want,(key,value,reason,want))
            rejected.append([key,value,want])
        else:
            raise ValueError(("accepted negative",key,value))
    out["rejected"]=rejected
    return out


if __name__=="__main__":
    print(json.dumps(main(),indent=2))
