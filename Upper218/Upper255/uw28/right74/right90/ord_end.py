"""Six affine endpoint certificates for ordinary right turns.

Each check uses four evaluations of a polynomial of degree <= 3 and exact
interval bounds for its Bernstein coefficients. No adaptive loop.
"""
from fractions import Fraction as F
from pathlib import Path
import importlib
import json
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from adjust import adjusted, profile, require
sys.path.insert(0,str(HERE.parent/"cross87"))
from design87 import iv, half, r, D, Dprime, sq

SPEED={210:"8.09",225:"8.20",240:"8.20",255:"7.84",270:"7.80",285:"7.75",300:"7.60"}
GROUPS=(("small-B",".024",".056","5.20"),("medium-B","-.109",".056","5.42"),
        ("large-B","-.109",".159",None),("first",".056",".100",None),
        ("second",".100",".1431",None),("third",".1431",".148",None))


def coefs(a,b,c,d):
    # Degree <= 3 on [0,1] evaluated at 0, 1/3, 2/3, 1.
    return a,(18*b-9*c-5*a+2*d)/6,(18*c-9*b-5*d+2*a)/6,d


def tangent(a,eh,t):
    # M_1 and derivative at t.
    K=half+(2*t-a)/(2*r)
    D0=2*a-t
    P=eh*K/D0
    T=eh*(K+P/(2*r))/(D0-2*P)
    P1=(eh/r+P)/D0
    A=(eh*(1+P1/2)/r+T*(1+2*P1))/(D0-2*P)
    return T,A


def bound(data,label,lo,hi,speed):
    a,e,hs,reach,W0,nodes=data
    l,h=iv(lo),iv(hi)
    W=iv(speed) if speed else W0
    f=iv(".005")
    X=1/(a+r/3)
    z=iv(0)
    if label=="small-B":
        M=e*hs*(half+(2*l-a)/(2*r))/(2*a-l)
        A=z
        require((2*e-M).l>0 and (W*(2*a-4*e-h)).l>iv(1).h,"small cap")
    elif label=="medium-B":
        M=A=z
        require((W*(2*a-2*f-h)).l>iv(1).h,"medium cap")
    elif label=="large-B":
        M=A=z
        require((W*(2*a-2*reach-iv(".056"))).l>iv(1).h,"large cap")
    elif label in ("first","second"):
        t=iv(".08") if label=="first" else h
        T,A=tangent(a,e*hs,t)
        M=T+A*(l-t)
    elif label=="third":
        M=a-D(l)
        A=-Dprime(l)
    else:
        raise ValueError("partition")
    require(M.l>=0 and A.l>=0 and (M+A*(h-l)).h<iv(".006").l,"lower contact")

    R=iv(".751")*sq(W)
    E=R*e
    def at(d):
        m=M+A*(d-l)
        first,last=m,f
        if label=="small-B":last=2*e
        if label=="medium-B":first=2*e
        if label=="large-B":first,last=f,reach
        k=half+(2*d-a+m)/(2*r)
        D0=2*a-2*m-d
        N=half+(d+a-m)/(2*r)
        V=1-e*(sq(X)/2+R-X*W*(half-(d+a)/(2*r)))
        U=iv("2.62")-iv(".38")*e*sq(W)+m/e
        require(D0.l>0 and k.l>0 and N.l>0,"denominator")
        triples=[]
        for B in (first,last):
            v=V-X*B
            w=W*(2*a-2*B-d)
            u=U*(2*a-B-m-d)
            for x,P in nodes:
                H=D0+x*N
                L=(P-B*x/e+E)*D0
                triples.append((v*H-L,w*H-L,u*H-k*L))
        return triples
    values=[at(d) for d in (l,(2*l+h)/3,(l+2*h)/3,h)]
    minima=[iv(1)]*3
    for i,row in enumerate(zip(*values,strict=True)):
        for j,y in enumerate(zip(*row,strict=True)):
            p=coefs(*y)
            v=min(p,key=lambda t:t.l)
            require(v.l>0,("coefficient",label,i,j,v.rep()))
            if v.l<minima[j].l:
                minima[j]=v
    return dict(group=label,at_left=M.rep(),slope=A.rep(),minima=[t.rep() for t in minima],
                coefficients=2*len(nodes)*3*4)


def prove(n,force=None):
    require(n in SPEED,"step")
    mod=importlib.import_module("right%d"%n)
    rows=adjusted(n,mod.PROFILE)
    c=getattr(mod,"Design%d"%n)(dict(parts=rows))
    profile(n,c.parts,mod.PROFILE)
    require(F(c.step)==F(n,10**6) and F(mod.RESERVE)==F("2.62"),"parameters")
    require([F(v) for v in c.bands[0]]==[0,F(".005"),F(c.hs)],"simple rate")
    require(F(c.pad)==F(c.taper)==0 and F(c.split)==F(".056"),"ordinary profile")
    W0=iv(force or SPEED[n])
    e=iv(c.step)
    reach=iv(c.limit)*e
    a=mod.span(".125310885334",".125310885335")
    require((D(a)+iv(".005")).h<iv(".148").l,"right endpoint")
    require((2*a-2*reach-iv(".159")).l>iv(".061").h,"global denominator")
    require((W0*(2*a-D(a)-3*reach)).h<iv(1).l,"large C comparison")
    require(iv("5.42").h<W0.l and W0.h<=iv(SPEED[n]).h,"speed")
    require(iv(".005").h<reach.l and reach.h<iv(".0156").l,"range")
    nodes=[(iv(0),iv(0))]+[(x,h+s*x) for x,h,s in c.points()]
    require(len(nodes)==11,"vertices")
    data=(a,e,iv(c.hs),reach,W0,nodes)
    groups=[bound(data,*args) for args in GROUPS]
    return dict(n=n,step=c.step,rows=rows,groups=groups,
                coefficients=sum(g["coefficients"] for g in groups))


def verify(n):
    case=prove(n)
    refused=[]
    for bad,want in (("6.5","coefficient"),("8.3","speed")):
        try:
            prove(n,bad)
        except ValueError as err:
            actual=err.args[0]
            require(actual==want or (type(actual) is tuple and actual[0]==want),"unexpected rejection")
            refused.append(actual)
        else:
            raise ValueError("accepted altered speed")
    case["refused"]=refused
    return case


def main():
    require(len(sys.argv) in (1,2),"arguments")
    ns=sorted(SPEED) if len(sys.argv)==1 else [int(sys.argv[1])]
    cases=[verify(n) for n in ns]
    return dict(status="ORDINARY",cases=cases)


if __name__=="__main__":
    print(json.dumps(main(),indent=2))
