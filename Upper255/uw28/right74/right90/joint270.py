"""Physical interfaces for e=.000270 at the original E*, d*. No search."""
import json
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from right270 import Design270, E, RESERVE, stop
from design87 import D, N, half, iv, middle, r, require, span, sq
from top44 import L, add, det, dot, j, k, mirror, mul, rot, sub, w, v

# First column: sin(angle from w); second column: PHYSICAL centre shift.
ROWS=[[".0195",".00065"],[".020",".00076"],[".021",".001"],
      [".022",".00125"],[".023",".00150"],[".024",".00180"],
      [".025",".00210"],[".026",".00240"],[".027",".00270"],
      [".028",".00300"],[".029",".00330"],[".030",".00360"],[".040",".00730"]]


def verify(rows=ROWS,beta=".005746",outer=".080",clearance=".0000332",
           rmax=".0007074",pivot=".045",lightest=".100",limit="53",second=".0156"):
    stop()
    c=Design270()
    require((E,c.step,c.hs,c.rotation,c.limit)==
            (".000270",".000270",".38895",".39295","53"),"design")
    e0=iv(".0001")
    e=iv(E)
    U=iv(RESERVE)
    reach=e*iv(limit)
    prev=iv(second)
    geo=middle()
    a,p,q=[geo[i]for i in ("a","p","q")]
    Da=D(a)
    G=L(Da)
    H=sub(G,(-half,a))
    A=mirror(q)
    gamma=-p[1]
    checks={}

    def ck(name,value,lo=None,hi=None):
        require(name not in checks,name)
        if lo is not None:
            require(iv(lo).h<value.l,(name,value.rep(),"lower",iv(lo).rep()))
        if hi is not None:
            require(value.h<iv(hi).l,(name,value.rep(),"upper",iv(hi).rep()))
        checks[name]=value.rep()

    def zero(name,x):
        require(name not in checks and x.l<=0<=x.h,(name,x.rep()))
        checks[name]=x.rep()

    eps0=e0/(a+r/3)
    eps=e/(a+r/3)
    mix=(eps-eps0)/(2*r-eps0)
    ck("tilt combination",mix,0,1)
    zero("tilt height",half+eps*r/3-(1-mix)*(half+eps0*r/3)-mix)
    zero("normal identity",sq(w[0]-v[0]/2-r*j[0])+sq(w[1]-v[1]/2-r*j[1]))
    ck("first reflected pose",a-iv(".108")-reach,0)
    ck("last reflected pose",a-iv(".077")-reach,0)
    ck("old restored pose",prev-reach,0)
    ck("small determinant both",iv(".06045")+a-reach-iv(".14252"),".0008")
    ck("static right gate",a+iv("-.109")-reach,0)
    ck("old gate",2*a-prev*2,0)
    # If h(q)-.5 is at least the new cost the auxiliary plane follows.
    lam=iv(beta)
    dep=span(".0051057893911894487378681867",".0051057893911894487378681868")
    k0=e/(gamma+eps*p[0])
    l0=(p[0]-eps*gamma)/(gamma+eps*p[0])
    threshold=lam*(dep+k0)/(1-lam*l0)
    ck("auxiliary beta",lam,0,".009")
    ck("auxiliary depth",dep,0,".04")
    ck("auxiliary coefficient",1-lam*l0,0)
    ck("auxiliary cost",threshold,".000031",clearance)
    ck("negative reserve",iv(".9")*e-iv(clearance),0)
    ck("credit 31",iv(".31")*e-iv(clearance),0)
    ck("failure t",dep+lam/2,0,".00798")
    ck("new branch t",(2*gamma*reach).root()-p[0]*reach,".00798",".108")
    ck("normal motion",iv("7.8")*e,0,".00212")
    ck("backup motion",iv("3.84")*e,0,".00212")
    ck("small motion",iv("4.52")*e,0,".00212")
    ck("large tilt deficit",iv(".0008")-iv("1.502")*iv(".000442"),0)
    ck("small start",e*(1-2*eps-iv("14.3")*e)-iv(".99863")*e0,0)
    ck("short reach",e*U/iv(".622"),".000442")
    ck("short reserve",e*U-iv(".000261"),0)
    ck("small contact cost",iv("4.52")*(half+(2*iv(".024")-a)/(2*r))+
       iv(".434")*e*sq(iv("4.52")),0,U)
    ck("long contact reserve",iv(".056")+(iv("3.2")+iv("2.65"))*e,None,a)
    require((U*e).h<=iv(rmax).l,"upper reserve")
    ck("static and short comparison",a+iv(rmax),None,".12603")
    # Large positive poses using the old support displacement require the
    # strengthened, not merely the former .31e0 credit in the new tilt.
    # REBALANCE (4) and signed-high §§1-2 with the increased angle.
    alpha=iv(".00212")
    tcap=iv(".00962")
    ck("forward reach",tcap-(dep+lam/2)-iv(".77")*alpha,0)
    P=add(N(a),q)
    horizontal=P[0]+half-q[1]*tcap
    ck("forward domain",horizontal-q[0],0)
    ck("forward lower",P[1]+q[0]*tcap-(1-sq(horizontal)).root(),"-.003")
    qspeed=a-tcap+(q[0]+q[1]/(2*r))*iv("-.003")-q[1]*a/r
    ck("q credit from .0011",iv(".0011")*(qspeed-iv(".696")*alpha),clearance)
    ck("positive angle domain",iv(2)-sq(alpha)/2,"1.999")
    ck("signed d",alpha/iv("1.999"),0,".00107")
    ck("signed L prime",half+(2*iv(".159")-iv(".1097"))/(2*r),0,".622")
    ck("signed L bottom",half-iv(".126")/(2*r)-iv("1.1")*alpha/(1-sq(alpha)).root(),0)
    ck("signed K",iv(".622")*alpha,0,".00132")
    q0=(1-sq(alpha)).root()-alpha/(2*r)
    ck("signed q den",q0,0)
    ck("signed q",alpha/q0,0,".00213")
    ck("signed q prime",1/((1-sq(alpha)).root()*sq(q0)),0,"1.01")
    ck("signed F prime",iv(".060")-iv("1.10")*(iv("1.01")*iv(".00132")+iv(".00213")*iv(".622")),".057")
    ck("signed C derivative",3*alpha/(2*r)+sq(alpha),0,".004")
    ck("signed root derivative",iv(".060")*iv(".996")/iv(".622")-(2+iv(".16")/(2*r))*alpha,".091")

    zero("A unit",dot(A,A)-1)
    zero("A j",dot(A,j)-gamma)
    zero("A N",dot(A,N(-a))+half)
    zero("G unit",dot(H,H)-1)
    ck("A w",dot(A,w),".849",".85")
    ck("A k",dot(A,k),".527",".528")
    ck("A Pl",dot(A,add(G,w)),".49984")
    ck("gamma",gamma,0,".472")
    ck("G terminal sign",dot(H,k),".512")
    ck("negative angle projection",iv(".472")*reach+iv("3.2")*e,0,".009")
    ck("long normal projection",iv(".527")*(a+iv(rmax)+iv(lightest)/2)+iv(".849")/2-half,".017")
    ck("long normal order",iv(".527")*(1-sq(half)).root()-iv(".85")/2,0)

    require(rows[0][0]==".0195" and len(rows)==13,"bands")
    sine=span(rows[0][0],outer)
    cosine=(1-sq(sine)).root()
    m=add(mul(cosine,w),mul(sine,k))
    ck("A m",dot(A,m),0)
    ck("tangent sign",dot(A,k)*cosine-dot(A,w)*sine,0)
    V=sub(G,N(reach-a))
    m0=add(mul(-half,V),mul((1/dot(V,V)-iv(".25")).root(),rot(V)))
    n0=add(V,m0)
    ell0=dot(m0,k)
    area=det(n0,m0)
    zero("circle G",dot(m0,m0)-1)
    zero("circle N",dot(n0,n0)-1)
    ck("circle sine",ell0,0,rows[0][0])
    ck("circle cosine",dot(m0,w),".99")
    ck("cone area",area,".5")
    ck("cone mu",det(n0,m)/area,".75")
    ck("n0 v",dot(n0,v),".85")
    ck("n0 j",dot(n0,j),".45")
    J=half+(a+Da+iv(".001"))/(2*r)
    K=2*a-Da-reach-iv(".00143")
    ck("Delta min",K,0)
    ck("Delta allowance",iv(".00143")-2*iv(".00071"),0)
    ck("J allowance",iv(".001")-iv(".00071"),0)
    factor=J*dot(n0,j)-K*dot(n0,v)
    ck("motion factor",factor,0)
    W=iv("3.84")
    price=(W*factor+iv(".791")*e*sq(W))/((1-sq(iv(outer))).root()*area)
    ck("cone price",price,0)
    scalar=checks
    panels=[]
    for i,(low,rate) in enumerate(rows):
        high=rows[i+1][0] if i+1<len(rows)else outer
        l,h,z=iv(low),iv(high),iv(rate)
        checks={"lower":low,"upper":high,"rate":rate}
        ck("interval",h-l,0)
        ck("positive",z,0)
        ck("ordinary contact",Da-a-iv(rmax)-z,0)
        ck("projection derivative",l-2*z,0)
        def test_pair(a,b,suffix):
            inner=iv(".527")-iv(".85")*b/(1+(1-sq(b)).root())-z-iv(".528")*(2*z/a).root()
            ck("factor"+suffix,inner,0)
            ck("static projection"+suffix,iv(".49984")+a*inner-half-iv(".472")*reach,0)
        if i+1==len(rows):
            cut=iv(pivot)
            ck("left split",cut-l,0)
            ck("right split",h-cut,0)
            test_pair(l,cut,"")
            test_pair(cut,h," upper")
        else:
            test_pair(l,h,"")
        d=l-ell0
        ck("increasing",d-e*price-z,0)
        ck("two circles",sq(d)/2-e*price*d-z*l,0)
        panels.append(checks)
    return dict(checks=scalar,panels=panels)


def main():
    out=verify()
    rejected=[]
    for key,value,want in (
        ("pivot",".075","static projection"),("pivot",".08","right split"),
        ("beta",".0058","auxiliary cost"),("outer",".0295","interval"),
        ("limit","58","old restored pose"),("second",".0142","old restored pose"),
        ("rmax",".0007073","upper reserve"),("lightest",".08","long normal projection"),
        ("clearance",".000031","auxiliary cost"),
        ("clearance",".000085","credit 31"),
        ("0",".00110","static projection"),("2",".00155","static projection")):
        options={key:value}
        if key.isdigit():
            copy=[row[:]for row in ROWS]
            copy[int(key)][1]=value
            options={"rows":copy}
        try:
            verify(**options)
        except ValueError as err:
            issue=err.args[0]
            if type(issue)is tuple:
                issue=issue[0]
            require(issue==want,(key,value,issue,want))
            rejected.append([key,value,want])
        else:
            raise ValueError(("accepted negative",key,value))
    return dict(status="PASS",step=E,**out,rejected=rejected)


if __name__=="__main__":
    print(json.dumps(main(),indent=2))
