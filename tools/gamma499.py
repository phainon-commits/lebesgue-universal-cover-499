"""Suggest rational coefficients for five unit-disk projections. Lean checks the rounded data."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).parent))
from coord499 import *
zero=(D(0),D(0))
def tangent(i):
    x=plus(R,sc(D(i)/24,sub(T,R)))
    bp,cp=ba(x),ch(x)
    b,c=-bp,d(cp)
    z=X(b,c)
    nz,mz=sub(z,N(b)),sub(z,L(c))
    sx,tx=sub(x,N(bp)),sub(x,L(cp))
    el=sub(L(c),M(cp))
    s=det(nru,tx)/det(sx,tx)
    t=det(sx,nru)/det(sx,tx)
    n=s*dot(sx,j)/dot(nz,j)
    l=t*dot(tx,k)/(-el[1])
    m=l*dot(el,k)/dot(mz,k)
    cols=sc(n,nz),sc(m,mz),sc(s,sx),sc(t,tx),sc(l,el)
    return cols + (D(1),D(0),D(0))
def normal(c):return plus(c[0],c[1])
def support(q):
    n,m,s,t,l,lam,B,C=q
    return (sum(map(norm,q[:5]))+dot(plus(n,s),N(0))+dot(sub(plus(m,t),l),L(0))+dot(l,M(0))-lam*hru
            -B*b0+C*da +abs(dot(sub(n,s),j)-B)+abs(dot(sub(m,l),k)-C)+abs(dot(t,k)+l[1])+
            sum(map(abs,sub(plus(s,t),sc(lam,nru)))))
def elt(n,i1,i2):
    x=det(n,i2)/det(i1,i2)
    y=det(i1,n)/det(i1,i2)
    return x,y
def columns():
    Uc=sub(U,N(-b0))
    Vc=sub(V,G)
    B=(Uc,zero,zero,zero,zero,D(0),dot(Uc,j),D(0))
    C=(zero,Vc,zero,zero,zero,D(0),D(0),dot(Vc,k))
    return [B]+[tangent(i) for i in range(25)]+[C]
def build(i):
    n,dotn=edges[i]
    cs=columns()
    pairs=[]
    for l,r in zip(cs,cs[1:]):
        a,b=elt(n,normal(l),normal(r))
        if a<0 or b<0:continue
        xy=tuple(plus(sc(a,x),sc(b,y)) for x,y in zip(l[:5],r[:5]))
        mul=tuple(a*x+b*y for x,y in zip(l[5:],r[5:]))
        p=xy+mul
        pairs.append((support(p)+sum(map(abs,sub(n,normal(p)))),p))
    assert pairs,i
    upper,vec=min(pairs)
    return vec, (dotn-upper)/norm(n)
if __name__=='__main__':
    for x in columns(): print(round(arg(normal(x)),11),float(norm(normal(x))),float(support(x)))
    gs=[]
    for i in range(346,405):
        vec,val=build(i)
        gs.append((val,i))
    print('worst',min(gs),'fails',[(i,float(v)) for v,i in gs if v<0])
