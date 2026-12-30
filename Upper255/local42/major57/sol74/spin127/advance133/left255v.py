"""Check the left/right joins for the compact e=255/10^6 certificate.
No angular search. Geometric bounds and outward rounding are verified separately.
"""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import ast
import json
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[4]
POLY=ROOT/"poly58"
RIGHT=ROOT/"uw28"/"right74"/"right90"
sys.path.insert(0,str(HERE))
sys.path.insert(0,str(RIGHT))
import entry215 as t
import transfer223 as tr
from adjust import adjusted, profile


def need(cond,why):
    if not cond:
        raise ValueError(why)


def constants(file,*keys):
    # Parse the published constant lists, do not run an area or angle verifier.
    tree=ast.parse(file.read_text(encoding="utf-8-sig"))
    seen={}
    for a in tree.body:
        if not isinstance(a,ast.Assign) or len(a.targets)!=1:
            continue
        key=getattr(a.targets[0],"id",None)
        if key in keys:
            need(key not in seen,"repeated parameter")
            seen[key]=ast.literal_eval(a.value)
    return [seen[key] for key in keys]


def geometry(M,factor="15.58"):
    a,n,u,top,dir0=M.a,M.n,M.U,M.S["R"],M.t
    ((br,gb),(cr,gc))=t.roots(top)
    t.zero(br-M.b0)
    t.zero(cr-M.c0)
    ((bu,_),(cu,_))=t.roots(u)
    t.zero(bu+M.b0)
    t.zero(cu-M.d0)
    for ent in t.sub(t.add(top,t.mul(M.g,dir0)),u):
        t.zero(ent)
    an,at=t.dot(M.gb,n),t.dot(M.gb,dir0)
    bn,bt=t.dot(M.gc,n),t.dot(M.gc,dir0)
    x=t.dot(gb,dir0)
    y=-t.Dprime(cr)*t.dot(gc,dir0)
    den=an*bt-at*bn
    need(den.l>0,"basis")
    pn=(at*y-bt*x)/den
    qt=(an*y-bn*x)/den
    need(pn.l>0 and qt.l>0 and (t.iv(factor)*pn-qt).l>0,"tangent")
    t.zero(-an*pn+at*qt-x)
    t.zero(-bn*pn+bt*qt-y)
    need((a-57*t.E-t.iv(".108")).l>0,"reflected right")
    need((M.Da-M.eta-t.iv(".0061")).l>0,"reflected upper")
    need((-u[0]+t.iv(".04445")*dir0[0]).l>0,"distance interval")
    need((t.sq(t.iv(".00642"))-t.sq(t.iv(".00085"))-t.sq(t.iv(".00091"))).l>0,
         "distance reserve")
    need((t.iv(".000255")-t.iv(".0001")).l>0 and (2*t.r-t.E/(a+t.r/3)).l>0,"tilt")
    return (qt/pn).rep()


def prices(table):
    orig,step,reserve=constants(RIGHT/"right255.py","PROFILE","E","RESERVE")
    need(F(step)==F(".000255") and F(reserve)==F("2.62"),"right step")
    rows=adjusted(255,orig)
    profile(255,rows,orig)
    exact=[(F(h),F(k)) for h,k in rows]
    need(exact==[(F(h,10**6),F(k,10**6)) for h,k in table],"right price")
    need(exact[-2:]==[(F(".99120"),F("3.284")),(F(".99720"),F("3.184"))],"tail")
    trl=tr.numbers(tr.PROFILES[255])
    major=list(zip(tr.HEAD+[trl[-1],F(".995")],trl[:-1]+[F("7.42"),F("3.35")],
                   strict=True))
    need(all(h<=u and k<=v for (h,k),(u,v) in zip(exact[:9],major,strict=True)),
         "transfer")
    # The eight majorants used in the left-hand argument.
    upper=[("0","57"),(".194","32.76"),(".236","27.94"),(".292","23.28"),
           (".356","19.61"),(".455","15.5"),(".8","7.42"),(".9972","3.25")]
    for (u,v),j in zip(upper,[0,1,2,3,4,6,7,9],strict=True):
        h,k=exact[j]
        need(h<=F(u) and k<=F(v),"left price")
    need(all(F(".527852")*(1-u*u)>2*u*F(".849337") for k,u in tr.PAIRS),
         "transfer tangent")
    return tuple((u-h)/(k-v) for (h,k),(u,v) in zip(exact,exact[1:]))


def bands(low):
    right,=constants(RIGHT/"belt255.py","ROWS")
    need([(F(a,10**4),F(b,10**6)) for a,b in low]==
         [(F(x),F(y)) for x,y,_,_ in right],"lower bands")
    need(all(0<z<=500 for x,z in low),"lower price")


def arc(x):
    right,=constants(RIGHT/"joint255.py","ROWS")
    need(x["denominator"]==10**8 and x["status"]=="PASS"
         and list(map(F,x["step"]))==[F(".000255")]*2,"arc step")
    rows=x["prices"]
    need([p[0]for p in rows]==list(range(39,160)),"arc order")
    peak=0
    for i,a,b,c,s,z,w in rows:
        need(a==min(c,s,z) and b==min(c,s,w) and min(a,b)>0,"arc min")
        lo,hi=F(i,2000),F(i+1,2000)
        left=[(".0195",".037",".00107")]+t.UPPER
        caps=[F(z0)for l,h,z0 in left if F(l)<=lo<hi<=F(h)]
        need(len(caps)==1,"left range")
        need(all(not(lo<F(l)<hi) for l,y in right),"right knot")
        limit=max((F(l),F(y))for l,y in right if F(l)<=lo)[1]
        need(F(max(a,b),10**8)<=min(caps[0],limit),"arc cap")
        peak=max(peak,a,b)
    return peak


def lines(table,joins):
    need(table["version"]==186 and table["count"]==len(table["lines"])==499,
         "compact")
    used=Counter()
    taken=[]
    for _,tag,i,j in table["lines"]:
        if tag not in ("tilt","left","top","right","join"):
            continue
        used[tag]+=1
        x=F(i,j)
        if tag=="left":
            need(0<=x<=F(".08"),"left parameter")
        if tag=="top":
            need(F("-.022")<=x<=F(".008823"),"top parameter")
        if tag=="right":
            need(0<=x<=F(".157"),"right parameter")
        if tag=="join":
            taken.append(x)
        if tag=="tilt":
            need(x==0,"tilt parameter")
    need(sorted(taken)==list(joins),"crossings")
    need(used==dict(tilt=1,left=94,top=39,right=275,join=9),"line counts")
    return dict(used)


def run():
    model=t.model()
    ratio=geometry(model)
    main=POLY/"joint186.py"
    price,low,src,digest=constants(main,"PRICE","BELT","ARC","ARCHASH")
    cp=json.loads((POLY/"compact186.json").read_text(encoding="utf-8-sig"))
    raw=(HERE/"arc218.json").read_bytes()
    need((ROOT/src).resolve()==(HERE/"arc218.json").resolve() and
         sha256(raw).hexdigest()==digest,"arc identity")
    a=json.loads(raw)
    joins=prices(price)
    bands(low)
    peak=arc(a)
    count=lines(cp,joins)
    refused=[]
    def deny(tag,fn):
        try:
            fn()
        except ValueError as err:
            need(err.args==(tag,),("wrong rejection",tag,err.args))
            refused.append(tag)
        else:
            raise ValueError(("accepted control",tag))
    deny("tangent",lambda:geometry(model,"15.57"))
    deny("right price",lambda:prices(price[:-1]+[(997200,3250000)]))
    deny("right price",lambda:prices(price[:-2]+[(991200,3350000),price[-1]]))
    deny("lower bands",lambda:bands(low[:-1]))
    deny("arc order",lambda:arc(dict(a,prices=a["prices"][1:])))
    bad=[row[:] for row in a["prices"]]
    bad[-1][2]+=1
    deny("arc min",lambda:arc(dict(a,prices=bad)))
    bad[0][1:]=[65001]*6
    deny("arc cap",lambda:arc(dict(a,prices=bad)))
    def one(tag,val):
        body=[row[:] for row in cp["lines"]]
        next(row for row in body if row[1]==tag)[2:]=[val.numerator,val.denominator]
        return dict(cp,lines=body)
    deny("top parameter",lambda:lines(one("top",F(".008824")),joins))
    deny("left parameter",lambda:lines(one("left",F(".08001")),joins))
    deny("right parameter",lambda:lines(one("right",F(".1571")),joins))
    deny("crossings",lambda:lines(one("join",F(".15")),joins))
    return dict(status="PASS",ratio=ratio,compact=count,arc_panels=len(a["prices"]),
                peak=peak,arc_sha256=digest,rejected=refused)


if __name__=="__main__":
    print(json.dumps(run(),sort_keys=True))
