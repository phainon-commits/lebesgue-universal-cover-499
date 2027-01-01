"""Integer test sets, exact hypotheses and curved strips for H8C search data.

H8C uses the indexing of Tomás Correia and Roberto Blanco Gómez.  The
coordinates here are newly constructed.  For P and H the tests below are
the definition of admissibility, independent of the generating formulas.
"""
from math import isqrt, factorial
from fractions import Fraction as F
from functools import lru_cache
from blocks import read_table,check
B=55
Q=1<<B
U=1<<144
def arctan(q):
    return sum((1 if j%2==0 else -1)*(U//((2*j+1)*q**(2*j+1))) for j in range(45))
PI=16*arctan(5)-4*arctan(239)
check(4**92*U<factorial(92) and 5**91>U and 3141592653589793238462643383279*U < (PI-1024)*10**30
          and (PI+1024)*10**30<3141592653589793238462643383280*U)

def trig(z):
    a=(z+PI)%(2*PI)-PI
    x,y,v=U,0,U
    for j in range(1,92):
        v=v*a//(j*U)
        w=v if j%4<=1 else -v
        if j%2: y+=w
        else: x+=w
    return x,y

def ray(m,d):
    return trig(PI*m//d)
def sub(p,q):
    return p[0]-q[0],p[1]-q[1]
def norm(p):
    return p[0]*p[0]+p[1]*p[1]
def cross(p,q):
    return p[0]*q[1]-p[1]*q[0]

def shrink(pt):
    return tuple((Q-4096)*x//U for x in pt)

def regular(n):
    if n==0:
        return [shrink((x//2,y//2)) for x,y in (ray(i,768) for i in range(1536))]
    c=ray(1,2*n)[0]
    pts=[]
    for j in range(n):
        dx,dy=ray(2*j+1,n)
        a,b=dx*U//(2*c),dy*U//(2*c)
        for k in range(64):
            x,y=ray(128*(2*j+1)-64+2*k,128*n)
            pts.append(shrink((x-a,y-b)))
    return pts

def reflect(half):
    half[0]=(0,half[0][1])
    half[-1]=(0,half[-1][1])
    return half+[(-x,y) for x,y in half[-2:0:-1]]

def five(c):
    x=(U*c[0])//c[1]
    y=x-U//2
    r,s=isqrt(U*U-x*x),isqrt(U*U-y*y)
    h=(2*r-4*s)//5
    out=[]
    for (a,b),(e,f),(g,j),k in [
        ((y,-s),(x,-r),(-y,h+s),64),
        ((U,0),(x,r),(-U//2,h+s-r),64),
        ((y,s),(-y,s),(0,h),33)]:
        for i in range(k):
            v=(64-i)*a+i*e
            w=(64-i)*b+i*f
            d=isqrt(v*v+w*w)
            out.append(shrink((g+v*U//d,j+w*U//d)))
    return reflect(out)

def odd(n,ang):
    k=(n-1)//2
    steps=[a*U//b for a,b in ang]
    def chain(a):
        z=(PI-a)//2
        vertices=[(0,0)]
        dirs=[]
        for i in range(k):
            ux,uy=trig(z)
            x,y=vertices[-1]
            vertices.append((x+ux,y+uy))
            dirs.append(z)
            if i<k-1: z+=PI-steps[i]
        return vertices,dirs
    def residual(a):
        return chain(a)[0][-1][0]+(-1)**k*(U//2)
    l,h=U//50,PI-2*sum(steps)-2*(U//50)
    sig=residual(l)
    check(sig*residual(h)<0)
    while h-l>1:
        m=(h+l)//2
        if sig*residual(m)>0: l=m
        else: h=m
    v,d=chain(l)
    heights=v+[(-x,y) for x,y in v[k:0:-1]]
    offset=sum(x[1] for x in heights)//n
    d=d+[PI if k%2 else 0]+[-z for z in d[::-1]]
    span=[l]+steps+[(PI-l)//2-sum(steps)]
    span+=span[k:0:-1]
    result=[]
    for i in range(n*32+1):
        j=(-1-2*(i//64))%n
        x,y=heights[j]
        u,w=trig(d[j]+span[j]*(i%64)//64)
        result.append(shrink((x+u,y+w-offset)))
    return reflect(result)

def cyclic(P):
    return zip(P,P[1:]+P[:1])
def regular_check(P,n):
    if n==0:
        check(len(P)==1536 and all(4*norm(x)<=Q**2 for x in P),'disc')
        return
    check(n in (3,5,7,9,11) and len(P)==n*64)
    # The approximations of the true circle centers are accurate within 4/Q.
    c=ray(1,2*n)[0]
    check(4*U<5*c)
    for i in range(n):
        x,y=ray(2*i,n)
        o=x*Q//(2*c),y*Q//(2*c)
        check(max(norm(sub(p,o)) for p in P)<=(Q-4)**2,'outside regular set')

def irregular_check(P):
    m=len(P)
    check(m in (320,448,576))
    for i,(x,y) in enumerate(P):
        check(P[-i]==(-x,y),'mirror')
        for j in range(i):
            X,Y=P[j]
            check((x-X)**2+(y-Y)**2<=Q**2,'diameter')

def validate(P,s):
    check(max(norm(p) for p in P)*100**2<58**2*Q**2)
    check(sum(a[1]<0<=b[1] for a,b in cyclic(P))==1,'turns')
    for a,b in cyclic(P):
        l2=norm(sub(a,b))
        z=cross(a,b)
        check(l2*10**8>Q**2 and l2*40**2<Q**2 and z>0 and z*z*10**6>s*s*Q**2*l2,'rays and inradius')

def bonus(P,disk=False):
    # Rounded down twice the area under the parabolic cap of a chord.
    return [isqrt(norm(sub(x,y)))**3//((3 if disk else 6)*Q**2) for x,y in cyclic(P)]

BASE=({'fam':'R','n':0,'lim':0,'div':0},{'fam':'R','n':3,'lim':7,'div':0},
      {'fam':'R','n':5,'lim':15,'div':30},{'fam':'R','n':7,'lim':10,'div':7})

@lru_cache(maxsize=1)
def bodies():
    tab=read_table()[0]['bodies']
    result=[]
    for idx,spec in enumerate(BASE+tuple(tab)):
        fam=spec['fam']
        n=spec.get('n',5)
        if fam=='R':
            P=regular(n)
            regular_check(P,n)
            r={0:499,3:422,5:474,7:487,9:492,11:494}[n]
            if idx>=4:
                check(n in (9,11) and spec['div']==n and spec['lim']==9)
        else:
            check(fam in ('P','H') and spec['div']==1 and spec['lim']==20)
            P=five(spec['c']) if fam=='P' else odd(n,spec['ang'])
            irregular_check(P)
            r=460
        validate(P,r)
        if idx>=2:
            check(31415*r*r+200000*r*spec['lim'] > 839000*10000,'stadium')
        result.append((P,bonus(P,idx==0),spec))
    return result

if __name__=='__main__':
    for i,(pts,g,spec) in enumerate(bodies()):
        print(i,spec['fam'],len(pts),min(g),max(g),sum(g))
