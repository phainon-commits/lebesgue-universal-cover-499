"""An upper bound from the sealed compact186 and new right supports.

When imported, build() also accepts externally certified left prices. The CLI
never takes unverified prices. Use --emit for the actual rational halfplanes.
"""
from fractions import Fraction as Q
from functools import cmp_to_key
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import right213 as cert
from right213 import E, I, SCALE, need, nodes

K = 10**26
AREA = 10**60
SOURCE = HERE.parent/"poly58"/"compact186.json"
PARENT = "cf6b4fb85c52d9182480982c4067defe603c1f5f6501790b3da1a667e68f21f2"
A = Q(".125310885334202342200325408937543146313652273124842738957858")
XEND = Q(15897,10**5)


def base():
    blob=SOURCE.read_bytes()
    need(sha256(blob).hexdigest()==PARENT,"parent identity")
    data=json.loads(blob)
    need(data["version"]==186 and data["count"]==len(data["lines"])==499,"parent rows")
    return data["lines"]


def value(x, table):
    for (a,b,*_), (c,d,*_) in zip(table,table[1:]):
        if a<=x<=c:
            return b+(d-b)*(x-a)/(c-a)
    raise ValueError("interpolation")


def row(tag,v,x,y,b):
    ax=x.l*K//SCALE
    ay=y.l*K//SCALE
    # Outward rounding for |X|,|Y| <= 1, in units of K**-1.
    c=-((-(b.h+x.h+y.h)*K)//SCALE)-ax-ay
    return [[ax,ay,c],tag,v.numerator,v.denominator]


def add_right(N):
    need(type(N) is int and 1<=N<=50000,"right resolution")
    table=nodes()
    grid={x for x,*_ in table if 0<x<XEND}
    grid.update(XEND*i/N for i in range(1,N+1))
    need(XEND**2<=Q(".157")**2*(1+XEND**2),"right endpoint")
    for x in sorted(grid):
        p=value(x,table)
        c=(1+I(x*x)).sqrt()-I(".5")+A*x-E*p
        yield row("r213",x,I(".5")-cert.r*x,cert.r+I(x/2),c)


def add_left(prices):
    # External hypothesis: for each i, h(m_{i/2000}) uses at least z/10^8.
    # This function does not prove those hypotheses.
    seen=set()
    for i,z in prices:
        need(type(i) is type(z) is int and 120<=i<=160 and 0<=z<=730000,'left range')
        need(i not in seen,'duplicate left price')
        seen.add(i)
        p=Q(i,2000)
        co=I(1-p*p).sqrt()
        c=1-co/2+p*(cert.D(I(A))-Q(z,10**8))
        yield row("l213",p,-co/2+cert.r*p,co*cert.r+I(p/2),c)


def det(x,y):
    return x[0]*y[1]-x[1]*y[0]


def intersect(x,y):
    a,b,c=x
    u,v,w=y
    return (c*v-b*w,a*w-c*u,a*v-b*u)


def polar_hull(rows):
    # Sort the points (a/c,b/c) exactly and drop nonvertices of the hull.
    need(all(r[0][2]>0 for r in rows),'origin')
    def cmp(A,B):
        p,q=A[0],B[0]
        return p[0]*q[2]-q[0]*p[2] or p[1]*q[2]-q[1]*p[2]
    ordered=sorted(rows,key=cmp_to_key(cmp))
    def chain(seq):
        out=[]
        for rec in seq:
            while len(out)>1:
                a,b,c=out[-2][0],out[-1][0],rec[0]
                if det(a,b)*c[2]+det(b,c)*a[2]+det(c,a)*b[2]>0:
                    break
                out.pop()
            out.append(rec)
        return out[:-1]
    return chain(ordered)+chain(reversed(ordered))


def validate(rows):
    h=[r[0] for r in rows]
    n=len(h)
    need(n>=3 and all(len(row)==3 and all(type(v) is int for v in row)
                     and row[2]>0 for row in h),'strict origin')
    V=[intersect(h[i-1],h[i]) for i in range(n)]
    need(all(z>0 for _,_,z in V),'angular order')
    upper=[y>0 or (not y and x>0) for x,y,_ in h]
    need(sum(upper[i] and not upper[i-1] for i in range(n))==1,'winding')
    s1=s2=0
    for i,(a,b,c) in enumerate(h):
        x,y,z=V[i]
        u,v,w=V[(i+1)%n]
        need(a*x+b*y==c*z and a*u+b*v==c*w,'incidence')
        need(a*(z*v-w*y)>b*(z*u-w*x),'edge order')
        s1+=((x*v-y*u)*AREA)//(2*z*w)
        s2-=((-(x*w+u*z)*(v*z-y*w)*AREA)//(2*(z*w)**2))
    need(0<=s2-s1<=2*n,'area')
    return s1,s2


def root(q):
    # An independent rational bracket, tighter than the construction grid.
    M=10**66
    p=isqrt(q.numerator*M*M//q.denominator)
    need(p*p*q.denominator<=q.numerator*M*M<(p+1)**2*q.denominator,'sqrt')
    return Q(p,M),Q(p+1,M)


def audit_right(rec,table):
    (a,b,c),tag,i,d=rec
    need(tag=='r213' and type(i) is type(d) is int and 0<i<d,'right key')
    x=Q(i,d)
    need(x*x<=(1+x*x)*Q(".157")**2,'arc')
    ((l,u,*_),(h,v,*_))=next((l,h) for l,h in zip(table,table[1:]) if l[0]<=x<=h[0])
    price=(u*(h-x)+v*(x-l))/(h-l)
    r0,r1=root(Q(3,4))
    lo,hi=root(1+x*x)
    dx=max(abs(Q(a,K)-Q(1,2)+rr*x) for rr in (r0,r1))
    dy=max(abs(Q(b,K)-x/2-rr) for rr in (r0,r1))
    need(Q(c,K)>=hi-Q(1,2)+A*x-E*price+dx+dy,'outward')


def dec(v):
    return '0.'+str(v).zfill(60)


def build(N=320, left=()):
    left=list(left)
    old=base()
    remaining=[row for row in old if row[1] not in ('right','join')]
    need(len(remaining)==215,'static group')
    rows=polar_hull(remaining+list(add_right(N))+list(add_left(left)))
    sealed={tuple(v[0]) for v in remaining}
    table=nodes()
    for rec in rows:
        if rec[1]=='r213':
            audit_right(rec,table)
        elif rec[1]!='l213':
            need(tuple(rec[0]) in sealed,"static row")
    return rows


def summary(rows):
    v0,v1=validate(rows)
    return dict(rows=len(rows),right=sum(r[1]=='r213' for r in rows),left=sum(r[1]=='l213' for r in rows),
                area_lower=dec(v0),area_upper=dec(v1))


def main():
    need(sys.argv[1:] in ([],["--emit"]),'usage: shape213.py [--emit]')
    cert.verify()
    rows=build()
    s=summary(rows)
    if len(sys.argv)==2:
        print(json.dumps(dict(version=213,count=len(rows),lines=rows),separators=(',',':')))
        return
    index=next(i for i,v in enumerate(rows) if v[1]=="r213")
    changed=json.loads(json.dumps(rows[index]))
    changed[0][2]-=4
    reverse=rows.copy()
    reverse[index],reverse[index+1]=reverse[index+1],reverse[index]
    tests=[('outward',lambda:audit_right(changed,nodes())),
           ('angular order',lambda:validate(reverse)),
           ('winding',lambda:validate(rows+rows))]
    out=[]
    for name,test in tests:
        try:
            test()
        except ValueError as exc:
            need(str(exc)==name,('bad reason',name,str(exc)))
            out.append(name)
        else:
            raise ValueError(('not rejected',name))
    print(json.dumps(dict(status="PASS",parent=PARENT,compact=summary(base()),new=s,
                          rejected=out),indent=2))


if __name__=="__main__":
    main()
