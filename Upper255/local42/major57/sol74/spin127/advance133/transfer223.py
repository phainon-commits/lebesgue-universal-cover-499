"""Seven quadratic tests replacing only CROSS87 (2) and its subdivision.
Exact rational arithmetic. No imports from the search or geometry packages.
"""
from fractions import Fraction as F
import json

def need(condition, message):
    if not condition:
        raise ValueError(message)

def numbers(s):
    return list(map(F,s.split()))

PROFILES={
    150: "102 56.25 48 40 33.6 28.95 26.5 0.8660",
    165: "92 51 43.5 36.4 30.5 26.3 24 0.8645",
    180: "84 46.6 39.7 33.15 27.85 24.1 22 0.8620",
    195: "77 43 36.6 30.5 25.7 22.2 20.3 0.8620",
    210: "71 39.85 34 28.3 23.87 20.58 18.85 0.8450",
    225: "66 37.2 31.7 26.4 22.25 19.18 17.59 0.8350",
    240: "61 34.85 29.7 24.75 20.85 17.95 16.49 0.8200",
    255: "57 32.76 27.94 23.28 19.61 16.87 15.5 0.8000",
    270: "53 30.9 26.35 21.95 18.49 15.92 14.62 0.7850",
}
HEAD=numbers("0 .194 .236 .292 .356 .414 .455")
PAIRS=[tuple(numbers(t)) for t in (
    ".1107 .178",".04354 .126",".0882 .163",".086 .162",".0783 .156",
    ".0707 .150",".0669 .147",".0614 .142",".0562 .138")]
LIM,EHI=F(".0153"),F(".000270")
R,U=F(".541"),F(".696")

def geometry():
    # The proof uses a in this entire interval.
    a,b,r,s=numbers(".125310885334 .125310885335 .866025403784 .866025403785")
    need(4*r*r<3<4*s*s and a<b,"radius")
    gl,gh=4*a/(1+4*b*b),4*b/(1+4*a*a)
    pl,ph=(1-4*b*b)/(1+4*b*b),(1-4*a*a)/(1+4*a*a)
    xl,xh=pl/2+r*gl,ph/2+s*gh
    yl,yh=r*pl-gh/2,s*ph-gl/2
    ul,uh=xl-F(".25")-s*b,xh-F(".25")-r*a
    vl,vh=yl-s/2+a/2,yh-r/2+b/2
    dl,dh=xl+yl/(2*s),xh+yh/(2*r)
    jl,jh=yl/s,yh/r
    sl=yl*(ul-b/r)-xh*vh
    sh=yh*(uh-a/s)-xl*vl
    ll,lh=1/(b+s/3),1/(a+r/3)
    vals=[
        (".471620",gl,gh,".471621"),(".881801",pl,ph,".881802"),
        (".849336",xl,xh,".849337"),(".527852",yl,yh,".527853"),
        (".490813",ul,uh,".490814"),(".157495",vl,vh,".157496"),
        ("1.154091",dl,dh,"1.154092"),(".609511",jl,jh,".609512"),
        (".544580",dl-jh,dh-jl,".544581"),(".048932",sl,sh,".048933"),
        ("2.415540",ll,lh,"2.415541"),
        (".394612",(r/3-b)*ll,(s/3-a)*lh,".394613")]
    for lo,x,y,hi in vals:
        need(F(lo)<x<=y<F(hi),lo)
    need(F(".250621")<2*a<2*b<F(".250622"),"twice a")
    need(F(".391")<F(".394612")-13*EHI and
         F(".394613")+F("2.415541")*LIM-13*F(".00015")<F(".432"),"h")
    need(F(".250621")-2*LIM-F(".056")>F(".1634"),"Delta minus")
    need(F(".751")/F(".1634")**2<F("28.2") and
         28*EHI<EHI*F("28.2")<F(".0077"),"q")
    need(F(".33")/F(".1634")**2<F("12.5"),"loss ratio")
    return len(vals)

def tangent(pair,b):
    k,u=pair
    m=(1-u*u)/(2*u)
    t=k/2+(F(".471621")/k-F(".881801"))*b
    g=F(".157495")-u-F(".009187")*m+(F(".849336")-F(".527853")*m)*t
    z=F(".048932")+F(".544581")*g+F(".609511")*(F(".250621")-b)-t
    o=t-F(".048932")-F("1.154092")*g-F(".609511")*b
    return t,g,z,o

def calculus():
    # m(C) and Z(C) for the reduction to B=C in CROSS87 (2).
    for strings in (".008 .0869 .9485 .317 3.30",".0153 .1202 .9343 .357 1.60"):
        x,y,z,w,m=numbers(strings)
        need(2*F(".471621")*x<y*y,"T radius")
        need(F(".990813")-F(".527853")*(y-F(".881801")*x)>z,"z lower")
        need(1-z*z<w*w,"sqrt upper")
        need(F(".471620")/y>F(".881802"),"T increasing")
        need((F(".527852")*z/w-F(".849337"))*
             (F(".471620")/y-F(".881802"))>m,"m")
    for strings in ("0 0 .023 .215 3.30",".008 .0798 -.09 .07 1.60"):
        x,t,g,zu,m=numbers(strings)
        need((t+F(".881802")*x)**2<=2*F(".471620")*x,"T lower")
        need((F(".157496")+F(".849337")*t-g)**2+
             (F(".990814")-F(".527852")*t)**2<1,"g upper")
        need(F(".048933")+max(F(".544580")*g,F(".544581")*g)
             +F(".609512")*(F(".250622")-x)-t<zu,"Z upper")
        need(F("2.415541")*zu<F(".391")*F(".544580")*m,"hR derivative")

def bounds():
    for pair in PAIRS:
        _,u=pair
        need(u>0 and F(".527853")*(1-u*u)>2*u*F(".849336"),"normal")
        for b in (F(0),LIM):
            t,g,z,o=tangent(pair,b)
            need(t>0 and g<0 and o>0,"sign")
    for b in (F(0),LIM):
        t,g,z,o=tangent(PAIRS[0],b)
        need(t<F(".108") and g>F("-.109") and F(".250622")-2*b-g<F(".33"),"global")
        need(z>F(".026") and o<F(".174"),"global support")
    need(F(".12531")-LIM-F(".109")>0,"N")
    q=F(".0077")
    need(F(".391")*F(".026")>F(".174")*q+
         F("12.5")*EHI*(R*F(".432")**2+U*q*q),"origin")
    need(F(".995")+q<F("1.003") and F("3.35")-2<F("1.5"),"upper f")
    # Tail, where B<=.00201. The product of the affine upper bounds
    # is increasing: positive derivative at the right endpoint suffices.
    b=F(".00201")
    need(F("7.42")*EHI<b,"tail domain")
    _,_,z0,o0=tangent(PAIRS[1],0)
    _,_,z1,o1=tangent(PAIRS[1],b)
    x=F(".031")
    f0=(F(".995")+q+F("3.35")*x)/(1+F("1.5")*x)
    f1=f0-x*b/EHI/(1+F("1.5")*x)
    need(z0>z1>0 and o1>o0>0 and f0>f1>0 and
         (o1-o0)*f1>o1*(f0-f1),"tail derivative")
    margin=F(".391")*z1-f1*o1-F("12.5")*EHI*(R*F(".432")**2+U*F("1.003")**2)
    need(margin>F(".0014"),"tail")
    return margin

def quadratic(e,x,y,pair):
    q=F("28.2")*e
    need(x>F(".16")*q,"normal floor")
    def value(b):
        _,_,z,o=tangent(pair,b)
        ell=F(".394612")+F("2.415540")*b-13*e
        A=(y+q*q-x*b/e)/(1+F("1.5")*x-F("1.24")*q)
        return ell*z-o*A-F("12.5")*e*(R*F(".432")**2+U*A*A)
    c=value(0)
    p,m=value(1),value(-1)
    u=(p+m)/2-c
    v=(p-m)/2
    need(u>0,"quadratic coefficient")
    margin=c-v*v/(4*u)
    need(margin>F(".00010"),"quadratic margin")
    return margin

def profile(n,description,pairs=PAIRS[2:]):
    e=F(n,10**6)
    params=numbers(description)
    need(len(params)==8 and len(pairs)==7,"counts")
    need(F(".00015")<=e<=EHI and 2<params[0] and params[0]*e<=LIM,"step")
    h=HEAD+[params[-1],F(".995")]
    k=params[:-1]+[F("7.42"),F("3.35")]
    need(all(x>y for x,y in zip(k,k[1:])),"decreasing")
    nodes=[(h[i+1]-h[i])/(k[i]-k[i+1]) for i in range(8)]
    need(nodes[0]>0 and nodes[-1]>F(".031") and
         all(x<y for x,y in zip(nodes,nodes[1:])),"ordered")
    return [quadratic(e,x,h[i]+k[i]*x,pairs[i]) for i,x in enumerate(nodes[:-1])]

def controls():
    row=PROFILES[255]
    cases=[
        ("step",lambda:profile(301,row)),
        ("step",lambda:profile(255,row.replace("57","62"))),
        ("counts",lambda:profile(255,row,PAIRS[2:-1])),
        ("decreasing",lambda:profile(255,row.replace("15.5","7"))),
        ("ordered",lambda:profile(255,row.replace("0.8000","0.9900"))),
        ("normal floor",lambda:quadratic(EHI,F(".001"),F(".4"),PAIRS[2])),
        ("quadratic margin",lambda:profile(255,row,[PAIRS[0]]*7))]
    found=[]
    for expected,test in cases:
        try:
            test()
        except ValueError as error:
            need(str(error)==expected,("different rejection",str(error)))
            found.append(expected)
        else:
            raise ValueError(("accepted",expected))
    return found

def run():
    scope=geometry()
    calculus()
    tail=bounds()
    results={n:[int(y*10**12) for y in profile(n,d)] for n,d in PROFILES.items()}
    return dict(scope="CROSS87(2)",status="PASS",denominator=10**12,constants=scope,
                tail=int(tail*10**12),lower=results,negative=controls())

if __name__=="__main__":
    print(json.dumps(run(),sort_keys=True))
