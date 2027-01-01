"""A short certificate using rational arithmetic for displacement and angle bounds.
All grid endpoints are explicit prospective brackets; only the checks certify them.
"""
import json
from fractions import Fraction as F
from math import isqrt

R=F(1441,20000)
S=10**12
ROWS=(
    ('0.838750',71137661823),
    ('0.838800',71275141946),
    ('0.839083',72048515872),
    ('0.8390831',72048787736),
    ('0.844075308908675',84579720954),
)
def need(x,m):
    if not x:
        raise ValueError(m)

def halfsums(x,n=20):
    need(isinstance(x,F) and 0<x<=F(1,5) and type(n) is int and n%2==0 and n>=2,'series')
    z=x
    total=F(0)
    for j in range(n):
        total+=z/(2*j+1)
        z*=-x*x
    return total,total+z/(2*n+1)

def mach():
    x=F(1,5);y=F(1,239)
    # (5+i)^4 (239-i) has equal positive real and imaginary parts.
    u,v=1,0
    for i in range(4):
        u,v=5*u-v,u+5*v
    need(239*u+v==239*v-u>0 and 0<y<x and 4*x<1,'Machin angle')
    lo,hi=halfsums(x)
    ml,mh=halfsums(y)
    return 16*lo-4*mh,16*hi-4*ml

def short():
    p=16*halfsums(F(1,5),4)[0]-F(4,239)
    root=F(173205,100000)
    need(p>F('3.141591') and root*root<3 and 0<6*R<root,'short inputs')
    q=3*R/(2-root*R)
    f=F('3.141591')/8+root/4+2*halfsums(q,4)[0]-3*R
    need(f>F('.83908312947'),'short inequality')
    return dict(argument=str(q),lower_floor_1e14=int(f*10**14))

def area(r):
    scale=10**38
    m=isqrt(3*scale*scale)
    low,high=F(m,scale),F(m+1,scale)
    need(low**2<3<high**2 and isinstance(r,F) and 0<6*r<low and high*r<2,'radius')
    pl,ph=mach()
    lo=pl/8+low/4+2*halfsums(3*r/(2-low*r))[0]-3*r
    hi=ph/8+high/4+2*halfsums(3*r/(2-high*r))[1]-3*r
    need(lo<hi and hi-lo<F(1,10**28),'precision')
    return lo,hi

def angle():
    l=F('1.73205')
    h=F('1.73206')
    u=F('.375')
    v=F('.38')
    need(l*l<3<h*h and 0<u<F(1,2)-R*h<F(1,2)-R*l<v,'u')
    need(l/3-R>F(1,2) and F(1,3)+R**2-l*R/3<F('.297'),'crossings')
    need(4/l+8*R/(l*u)<F('3.20'),'g')
    need(F(18,4)+12/v+8/v**2>91>9*6*h*F('.297')*F('3.20'),'angle')
    return str(3*R**3)

def row(target,k):
    need(type(k) is int and type(target) is str,'target format')
    left=area(F(k,S))
    right=area(F(k+1,S))
    t=F(target)
    need(left[1]<t<right[0],'grid')
    return dict(target=target,low=f'0.{k:012}',high=f'0.{k+1:012}',
                minimum_gap_1e20=int(10**20*min(t-left[1],right[0]-t)))

def verify():
    lo,hi=area(R)
    need(F('.839083545912340764354653')<lo<hi<F('.839083545912340764354654'),'M')
    brackets=[row(*pair) for pair in ROWS]
    bad=[]
    for i,(fn,message) in enumerate([
             (lambda:halfsums(F(1,3)),'series'),
             (lambda:halfsums(F(1,5),5),'series'),
             (lambda:area(-R),'radius'),
             (lambda:area(F(1,2)),'radius'),
             (lambda:row('.838800',True),'target format'),
             (lambda:row('.838800',ROWS[1][1]+1),'grid'),
             (lambda:row('.838800',ROWS[1][1]-1),'grid'),
             (lambda:row('.839083',ROWS[3][1]),'grid')]):
        try:fn()
        except ValueError as exc:
            need(str(exc)==message,'wrong diagnostic')
            bad.append([i,message])
        else:raise ValueError('required rejection')
    return dict(short=short(),angle_factor=angle(),roots=brackets,
                M_floor_1e24=int(lo*10**24),rejected=bad,status='PASS')

if __name__=='__main__':
    print(json.dumps(verify(),sort_keys=True,indent=2))
