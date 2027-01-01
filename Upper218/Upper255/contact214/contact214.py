"""Diameter-one support propagation. All coordinates are integers.
Rows have format [[a,b,c], tag, k, g].  The caller supplies the already
certified parent support table.  Only the new rows are derived here.
"""
from math import isqrt
TAG='extend214'
DEFAULT=tuple(range(5,596,5))
G=10**6

def need(ok,tag):
    if not ok:raise ValueError(tag)

def vec(x):
    need(type(x) in (tuple,list) and len(x)==3 and all(type(y)is int for y in x)
         and x[2]>0 and (x[0] or x[1]),'integer row')
    return x

def combine(n,t,k,g=G):
    a,b,c=vec(n);u,v,d=vec(t)
    need(type(g)is int and type(k)is int and g>0 and k!=0,'integer index')
    D=a*v-b*u
    need(D!=0,'independent normals')
    A=g*D-k*(a*u+b*v)
    B=k*(a*a+b*b)
    if D<0:D,A,B=-D,-A,-B
    need(A>0 and B>0,'positive cone')
    return g*a-k*b,g*b+k*a,A,B,D

def permits(n,t,row):
    """Exact verification by squaring with the signs fixed first."""
    a,b,c=vec(n);u,v,d=vec(t);x,y,z=vec(row)
    D=a*v-b*u;A=x*v-y*u;B=a*y-b*x
    if D<0:D,A,B=-D,-A,-B
    if min(A,B,D)<=0:return False
    p=A*A*(a*a+b*b)
    q=D*D*(x*x+y*y)
    e=D*z-A*c-B*d
    # Need e + sqrt(p) >= sqrt(q).
    if e<0:
        s=p-q-e*e
        return s>=0 and s*s>=4*e*e*q
    s=q-p-e*e
    return s<=0 or s*s<=4*e*e*p

def derive(n,t,k,g=G):
    x,y,A,B,D=combine(n,t,k,g)
    a,b,c=n;d=t[2]
    # A/D may be very large. Divide at an adaptive integer scale.
    scale=2*(1+A//D)+2
    hi=(1+isqrt((x*x+y*y)*scale**2))*D-A*isqrt((a*a+b*b)*scale**2)
    z=-(-(hi+scale*(A*c+B*d))//(scale*D))
    need(permits(n,t,[x,y,z]),'root bound')
    if z>1 and permits(n,t,[x,y,z-1]):z-=1
    need(z>1 and not permits(n,t,[x,y,z-1]),'minimal ceiling')
    return [x,y,z]

def where(rows):
    stop=next(i for i,r in enumerate(rows) if r[1]=='top')
    need(stop>0 and rows[stop-1][1] in ('right','r213'),'right endpoint')
    [tilt]=[r[0] for r in rows if r[1]=='tilt']
    return stop,rows[stop-1][0],tilt

def augment(rows,indices=DEFAULT,g=G):
    stop,n,t=where(rows)
    ks=list(indices)
    need(ks and all(type(k)is int and k>0 for k in ks)and ks==sorted(set(ks)),'index order')
    return list(rows[:stop])+[[derive(n,t,k,g),TAG,k,g]for k in ks]+list(rows[stop:])

def check(rows,out,indices=DEFAULT,g=G):
    stop,n,t=where(rows)
    ks=list(indices)
    need(len(out)==len(rows)+len(ks)and list(out[:stop])==list(rows[:stop])
         and list(out[stop+len(ks):])==list(rows[stop:]),'parent retention')
    for i,k in enumerate(ks,stop):
        w,label,r,s=out[i];x,y,z=vec(w);a,b,c=n
        need(label==TAG and type(r)is int and type(s)is int and (r,s)==(k,g)
             and (x,y)==(g*a-k*b,g*b+k*a),'new normal')
        need(permits(n,t,w) and z>1 and not permits(n,t,[x,y,z-1]),'new support')
    return len(ks)
