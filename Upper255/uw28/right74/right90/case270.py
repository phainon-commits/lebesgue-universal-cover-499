"""Local comparison checks used in RIGHT270. No angle boxes. Optional local table scan."""
from pathlib import Path
import sys,json
from fractions import Fraction as F
sys.path.insert(0,str(Path(__file__).resolve().parent))
from right270 import Design270,E,RESERVE,stop
from belt270 import ROWS as LOW
from joint270 import ROWS as HIGH
from design87 import D,N,half,iv,middle,r,require,span,sq
from top44 import L,add,sub,dot,rot,j,k,v,w,det,mirror

GEO=middle()


def verify(step=E,credit=".0000332",aux=".005746",depth=".0051057893911894487378681868",
           threshold=".0195",low_z=".00050",cap=".00730",cut=".017",short=".000442",
           alpha=".00212",last=".0111",floor=".06045",left=".010"):
    stop()
    c=Design270()
    a,p,q,n=[GEO[key] for key in ("a","p","q","n")]
    X=1/(a+r/3)
    e=iv(step)
    D2=e*iv(c.limit)
    U=iv(RESERVE)*e
    Da=D(a)
    G=L(Da)
    H=sub(G,(-half,a))
    P=add(N(a),q)
    gamma=-p[1]
    Jq=rot(q)
    z=iv(low_z)
    g=iv(cap)
    b=iv(floor)
    A=iv(alpha)
    Y=iv(short)
    Z=iv(last)
    C=iv(credit)
    lam=iv(aux)
    delta=iv(depth)
    eps=e*X
    eps0=iv(".0001")*X
    values={}
    def show(label,x):
        x=iv(x)
        require(label not in values and x.l>0,(label,x.rep()))
        values[label]=x.rep()
    show("GIc lower direction",det(H,p))
    show("GIc forward",dot(H,p))
    show("GIc to G",dot(H,k)-iv(".512"))
    show("GIc tangent",-dot(H,rot(p)))
    show("TeIe projection",dot(v,Jq))
    show("HUe projection",gamma)
    show("upper direct",Da-a-U-g)
    show("upper .1281",Da-iv(".1281")-g)
    show("upper old",Da-iv(".140789")-z)
    show("left boundary",iv(".31")*e-C)
    show("x threshold",b)
    show("last angle sine",Z-sq(Z)*Z/6-iv(".011"))
    show("last contact",iv(".109")-(1+2*r)*Z)
    show("positive E minus",iv(".0037")-2*r*A)
    show("short angle in domain",A-Y)
    show("full old tilt",eps-eps0)
    show("upper tilt slope",2*r-eps)
    v0=lam*(delta+e/(gamma+eps*p[0]))/(1-lam*(p[0]-gamma*eps)/(gamma+eps*p[0]))
    show("auxiliary cost",C-v0)
    show("old credit exclusion",v0-iv(".000031"))
    show("static lower E",iv(".000087")-C)
    show("static fall cost",iv(".00235")-C)
    show("negative cost",iv(".9")*e-C)
    show("old credit usable",iv(".000031")-lam*(delta+iv(".0001")/(gamma+eps0*p[0]))/
         (1-lam*(p[0]-gamma*eps0)/(gamma+eps0*p[0])))
    t=(2*gamma*D2).root()-p[0]*D2
    dx=p[0]*q[1]-gamma*q[0]
    dy=p[0]*q[0]+gamma*q[1]
    Lq=p[0]*P[0]+gamma*P[1]-half
    show("decreasing projection",dx)
    show("projection .065",iv(".065")-dx)
    show("positive projection",dy)
    show("T at D2",iv(".108")-t)
    show("negative E reserve",Lq-dx*t-iv(".000087"))
    show("static both",t-delta-lam/2)
    show("short case t slope",dx-Y*dy)
    rate=gamma*P[0]-p[0]*P[1]-dy*t+(p[0]-gamma/(2*r))*iv(".159")+gamma*a/r
    show("C rate monotone",p[0]-gamma/(2*r))
    show("short case C",Lq-dx*t-Y*rate-iv(".791")*sq(Y)-iv(".00003"))
    for x0 in ("-.109",".159"):
        for c0 in (b,a):
            d=iv(x0)
            show("motion norm "+str(len(values)),sq(iv(".26"))-sq(d)-sq((d-2*c0)/(2*r)))
    show("tangent speed",iv(".77")-half-iv(".26")-iv(".501")*A)
    show("reflected static",a-D2-iv(".109"))
    show("both fail cutoff",b+a-D2-iv(".14252")-iv(".0008"))
    show("right true motion",iv(".0008")-iv("1.502")*Y)
    show("short no high trim",U-iv(".622")*Y)
    show("short v clearance old",iv(".000426")-eps0)
    show("short v warning new",eps-iv(".000426"))
    show("early rate gap",e*(1-2*eps-iv("14.3")*e)-iv(".99863")*iv(".0001"))
    show("positive residual",iv(".0016")-iv(".696")*A)
    show("small solution denominator",2*a-4*e-iv(".024"))
    show("small full cutoff",iv(".0222")-((4*gamma*e).root()-p[0]*2*e))
    show("new high price",g-iv(".00450"))
    show("negative low",iv(".00242")-(iv("3.2")+iv("3.84"))*e-z)
    show("negative contact positive",a-D2-(iv("3.2")+iv("3.84"))*e)
    show("negative recovery",a-iv(".056")-(iv("3.2")+iv("2.65"))*e)
    show("negative A",iv(".009")-iv(".472")*D2-4*e)
    show("negative reroute lower",iv("3.60")*e-iv(".000426"))
    show("negative reroute upper",iv(".0011")-iv("3.60")*e)
    show("Belt upper projection",iv(".017")-iv(".010")-iv("3.5")*e)
    zeta=span("-.022",left)
    mk=(dot(n,k)+zeta*dot(rot(n),k))/(1+sq(zeta)).root()
    show("upper normal start",mk-iv(".1"))
    show("upper normal stop",half-mk)
    require(F(threshold)==F(HIGH[0][0])==F(c.cutoff),"high join")
    require(F(LOW[-2][0])==F(cut)<F(LOW[-1][0])<F(threshold),"belt knot")
    require(F(low_z)==max(F(row[1]) for row in LOW),"low endpoint")
    require(F(cap)==max(F(row[1]) for row in HIGH),"high endpoint")
    require(F(c.step)==F(step) and F(RESERVE)==F("2.62"),"selection")
    return values


def scan_arc(table):
    require(table['status']=='PASS' and len(table['step'])==2 and all(F(x)==F(E) for x in table['step']),"arc step")
    D=table["denominator"]
    require(type(D) is int and D==10**8,"arc scale")
    rows=table['prices']
    require(len(rows)==121,"arc count")
    right=[(F(x),F(y)) for x,y in HIGH]
    edges=[p[0] for p in right]+[F(".080")]
    top=0
    for i,row in enumerate(rows,39):
        require(len(row)==7 and all(type(x) is int for x in row) and row[0]==i,"arc order")
        x,y=F(i,2000),F(i+1,2000)
        h,k=row[1:3]
        require(0<h and 0<k,"arc sign")
        bands=[t for j,(b,t) in enumerate(right) if b<=x and y<=edges[j+1]]
        require(len(bands)==1,"arc seam")
        require(max(h,k)<=730000,"arc left charge")
        require(F(max(h,k),D)<=bands[0],"arc charge")
        top=max(top,h,k)
    return top


def check_arc(table):
    top=scan_arc(table)
    rows=table['prices']
    def refuse(i,col,val,reason):
        r=[record[:] for record in rows]
        r[i][col]=val
        try:
            scan_arc(dict(table,prices=r))
        except ValueError as err:
            require(err.args[0]==reason,("unexpected rejection",reason,err.args))
            return reason
        raise ValueError(("accepted bad arc",reason))
    return dict(panels=len(rows),peak=top,rejected=[
        refuse(-1,2,730001,"arc left charge"),
        refuse(0,1,65001,"arc charge"),
        refuse(31,0,69,"arc order"),
        refuse(30,2,-1,"arc sign")])


def main():
    checks=verify()
    refused=[]
    for key,value,want in (
        ("credit",".000031","auxiliary cost"),
        ("credit",".000085","left boundary"),
        ("aux",".0058","auxiliary cost"),
        ("threshold",".0196","high join"),
        ("cut",".014","belt knot"),
        ("cut",".0195","belt knot"),
        ("low_z",".000499","low endpoint"),
        ("cap",".00731","high endpoint"),
        ("short",".00055","right true motion"),
        ("alpha",".0022","positive E minus"),
        ("last",".011","last angle sine"),
        ("floor",".03","both fail cutoff"),
        ("left",".05","upper normal start")):
        try:
            verify(**{key:value})
        except ValueError as err:
            tag=err.args[0]
            if isinstance(tag,tuple):tag=tag[0]
            require(tag==want,(key,value,tag,want))
            refused.append([key,value,want])
        else:
            raise ValueError(("false acceptance",key,value))
    # Test the optional scanner at the right-hand caps without a left certificate.
    fixture=[]
    for i in range(39,160):
        cap=min(F(".00730"),max(F(y) for x,y in HIGH if F(x)<=F(i,2000)))
        value=int(cap*10**8)
        fixture.append([i,value,value,value,value,value,value])
    test=check_arc(dict(status="PASS",step=[E,E],denominator=10**8,prices=fixture))
    return dict(status="PASS",checks=checks,rejected=refused,scanner_selftest=test)


if __name__=="__main__":
    require(len(sys.argv) in (1,2),"arguments")
    answer=main()
    if len(sys.argv)==2:
        answer["arc"]=check_arc(json.loads(Path(sys.argv[1]).read_text(encoding="utf-8-sig")))
    print(json.dumps(answer,indent=2,sort_keys=True))
