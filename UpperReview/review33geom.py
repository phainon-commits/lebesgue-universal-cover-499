"""Astra's independent geometric acceptance tests for the series 217/218.
No imports from the table builder or the placement proof. Dyadic intervals.
The two top equations are phase and squared distance from L(a) to RU.
"""
from fractions import Fraction as Q
from math import isqrt
import json
from pathlib import Path
import os

S = 1 << 320
K = 10**26

def need(test, what):
    if not test:
        raise ValueError(what)

def stop():
    f=os.environ.get("RESEARCH_GUARD_STOP_FILE")
    if f and Path(f).exists():
        raise SystemExit(75)

def iv(x):
    if isinstance(x, Box):
        return x
    if type(x) is int:
        return Box(x*S, x*S)
    if not isinstance(x, (Q,str)):
        raise TypeError(("interval input",type(x)))
    q=Q(x)*S
    return Box(q//1,-((-q)//1))

def pos(x, tag):
    need(iv(x).lo>0, tag)

def bmin(*v):
    return Box(min(iv(x).lo for x in v),min(iv(x).hi for x in v))

def bmax(*v):
    return Box(max(iv(x).lo for x in v),max(iv(x).hi for x in v))

def sq(x):
    return x*x

def root(x):
    return x.sqrt()

def tick(x):
    u=(x.lo+x.hi)//2
    return Box(u,u)

def floor(x, scale=10**15):
    return iv(x).lo*scale//S

def ceil(x,scale=10**15):
    return -floor(-iv(x),scale)

class Box:
    __slots__=('lo','hi')
    def __init__(self,l,h):
        if type(l) is not int or type(h) is not int or l>h:
            raise ValueError("interval endpoints")
        self.lo,self.hi=l,h
    def __add__(x,y):
        if isinstance(y, Diff):return NotImplemented
        y=iv(y)
        return Box(x.lo+y.lo,x.hi+y.hi)
    __radd__=__add__
    def __neg__(x):
        return Box(-x.hi,-x.lo)
    def __sub__(x,y):
        if isinstance(y, Diff):return NotImplemented
        return x+(-iv(y))
    def __rsub__(x,y):
        return (-x)+y
    def __mul__(x,y):
        if isinstance(y, Diff):return NotImplemented
        if type(y) is int and y>=0:return Box(y*x.lo,y*x.hi)
        y=iv(y)
        a,b,c,d=x.lo,x.hi,y.lo,y.hi
        if min(a,c)>=0:
            return Box((a*c)>>320,-((-b*d)>>320))
        t=(a*c,a*d,b*c,b*d)
        return Box(min(t)>>320,-((-max(t))>>320))
    __rmul__=__mul__
    def __truediv__(x,y):
        if isinstance(y, Diff):return NotImplemented
        y=iv(y)
        if y.lo<=0<=y.hi:
            raise ValueError("interval division")
        if y.hi<0:return (-x)/(-y)
        lo=y.hi if x.lo>=0 else y.lo
        hi=y.lo if x.hi>=0 else y.hi
        return Box((x.lo<<320)//lo,-((-x.hi<<320)//hi))
    def __rtruediv__(x,y):
        return iv(y)/x
    def sqrt(x):
        if x.lo<0:raise ValueError("negative radicand")
        a,b=isqrt(x.lo<<320),isqrt(x.hi<<320)
        return Box(a,b+int(b*b<x.hi<<320))
    def mag(x):
        return max(-x.lo,x.hi)
    def bounds(x,m=10**60):
        return [floor(x,m),ceil(x,m)]
    def __repr__(x):
        return str(x.bounds(10**25))+'/1e25'

class Diff:
    __slots__=('f','g','h')
    def __init__(self,x,y=0,z=0):
        self.f=iv(x)
        self.g=iv(y)
        self.h=iv(z)
    def __add__(x,y):
        if not isinstance(y,Diff):y=Diff(y)
        return Diff(x.f+y.f,x.g+y.g,x.h+y.h)
    __radd__=__add__
    def __neg__(x):return Diff(-x.f,-x.g,-x.h)
    def __sub__(x,y):return x+(-y)
    def __rsub__(x,y):return (-x)+y
    def __mul__(x,y):
        if not isinstance(y,Diff):y=Diff(y)
        return Diff(x.f*y.f,x.g*y.f+x.f*y.g,x.h*y.f+x.f*y.h)
    __rmul__=__mul__
    def inverse(x):
        z=1/x.f
        return Diff(z,-x.g*z*z,-x.h*z*z)
    def __truediv__(x,y):
        return x*(y.inverse() if isinstance(y,Diff) else 1/iv(y))
    def __rtruediv__(x,y):
        return x.inverse()*y
    def sqrt(x):
        a=root(x.f)
        return Diff(a,x.g/(2*a),x.h/(2*a))

def add(x,y):return (x[0]+y[0],x[1]+y[1])
def sub(x,y):return (x[0]-y[0],x[1]-y[1])
def mul(t,x):return (t*x[0],t*x[1])
def dot(x,y):return x[0]*y[0]+x[1]*y[1]
def det(x,y):return x[0]*y[1]-x[1]*y[0]
def J(x):return (-x[1],x[0])
def norm(x):return root(dot(x,x))
def perp(x):return (x[1],-x[0])
def meet(P1,P2):
    d=sub(P2,P1)
    return mul(H,add(add(P1,P2),mul(root(4/dot(d,d)-1),J(d))))

A=Q('.125310885334202342200325408937543146313652273124842738957858')
a=iv(A)
H=iv('.5')
r=root(iv(3))/2
u=(iv(1),iv(0))
v=(H,r)
w=(-H,r)
j=J(v)
k=perp(w)
e=iv('.000255')
p=e/(a+r/3)
eta=a+iv('.0006681')
px=(1-4*a*a)/(1+4*a*a)
ga=4*a/(1+4*a*a)
P=(px,-ga)
q=add(mul(px,v),mul(-ga,j))

def reflect(y):
    return (-H*y[0]+r*y[1],r*y[0]+H*y[1])

def N(b):return add(mul(-H,v),mul(b,j))
def L(c):return add(mul(-H,w),mul(c,k))
def M(d):return (-H,d)
def D(c):return root(1-sq(r*c+iv('.75')))+(c-r)/2
def normal(l):return add(mul(root(1-l*l),w),mul(l,k))
Da=D(a)

def points(b,c):
    return meet(N(b),L(c)),meet(N(-b),L(D(c)))

def top_eq(b,c):
    R,U=points(b,c)
    Z=sub(reflect(U),(iv(0),b+c))
    d=sub(U,R)
    return dot(Z,Z)-H*H, sq(det(d,sub(L(a),R)))-dot(d,d)

B0=Q('.0368378715671511812792807558363583058')
C0=Q('.1256918459672859655071567605060094300')

def top(b=B0,c=C0,rad=Q('1e-29')):
    need(0<rad<=Q('1e-20'),'top radius')
    X=tuple(iv(x) for x in (b,c))
    radius=iv(rad)
    boxes=tuple(Box(x.lo-radius.hi,x.hi+radius.hi) for x in X)
    f=top_eq(*X)
    F,G=top_eq(Diff(boxes[0],1,0),Diff(boxes[1],0,1))
    jac=((F.g,G.g),(F.h,G.h))
    det0=det(*jac)
    need(det0.lo>0 or det0.hi<0,'nonzero determinant')
    rows=[tuple(tick(i/det0) for i in row) for row in ((G.h,-F.h),(-G.g,F.g))]
    need(det(*rows).lo*det(*rows).hi>0,'invertible')
    Z=[]
    log=[]
    for i,row in enumerate(rows):
        q0=dot(row,f)
        slope=sum((int(i==k)-dot(row,col)).mag() for k,col in enumerate(jac))
        need(slope*10**17<S,'top Jacobian')
        err=-((-slope*radius.hi)//S)
        need(q0.mag()+err<radius.lo,'top inclusion')
        Z.append(X[i]-q0+Box(-err,err))
        log.append([slope,q0.mag(),err])
    b,c=Z
    need(all(y.lo<=0<=y.hi for y in top_eq(b,c)),'top residuals')
    R,U=points(b,c)
    t=mul(1/norm(sub(U,R)),sub(U,R))
    n=perp(t)
    pos(dot(t,sub(R,L(a))),'forward tangency')
    pos(dot(n,sub(R,L(a))),'outward tangency')
    pos(norm(sub(R,L(a)))-1,'external tangent')
    pos(det(n,t),'turn')
    Z=mul(2,sub(reflect(U),(iv(0),b+c)))
    s=Z[1]
    pos(s-iv('.0986'),'phase lower')
    pos(iv('.099')-s,'phase upper')
    need(Z[0].lo>0,'phase cosine')
    H0=sub(L(c),M(D(c)))
    pos(dot(k,H0),'tangent denominator')
    Bc=-s*H0[1]/dot(k,H0)
    return dict(b=b,c=c,d=D(c),U=U,R=R,n=n,t=t,sd=s,nS=reflect(Z),Bc=Bc,contraction=log)

def top_line(T,pivot=iv('.00659')):
    x=iv('.0134')
    y=iv('.008823')
    m=add(T["n"],mul(x,T["t"]))
    m0=add(T["n"],mul(y,T["t"]))
    # Geometric interpolation at the old line, evaluated on the cut station.
    z=sub(T["U"],mul(pivot,T["t"]))
    h=dot(m,z)+norm(m0)+dot(m0,sub(L(eta),z))
    return m,h

def old_line(T):
    m=add(T["n"],mul(iv('.008823'),T["t"]))
    return m,norm(m)+dot(m,L(eta))

def left_line(index,z):
    l=iv(Q(index,2000))
    m=normal(l)
    return m,1+dot(m,L(Da-iv(Q(z,10**8))))

def wide_interpolate(i,j,cost,line):
    # Coefficients via signed areas in the original x,y coordinate system.
    l,h=iv(Q(j,2000)),iv(Q(i,2000))
    source,target=normal(l),normal(h)
    n,val=line
    c=det(source,n)
    if i==j:return cost
    first=det(target,n)/c
    second=det(source,target)/c
    pos(first,"first coefficient")
    pos(second,"second coefficient")
    extra=first*(1+dot(source,L(Da-cost)))+second*val
    return (1+dot(target,L(Da))-extra)/h

def geometry(T):
    # Original real support assumptions with the inherited algebraic brackets.
    Z=(H,-a)
    R0=mul(1/(2*(r*px+ga/2)),(-r,H))
    s0=root(1-sq(H-R0[0]))-R0[1]
    Zb=mul(-1,N(a))
    Te=meet((H,-s0),Zb)
    depth=Q('.000294675103739018489922982450')
    spread=Q('1e-23')
    E=Box(iv(depth-spread).lo,iv(depth+spread).hi)
    en=(-r,-H)
    value=H-E-dot(en,Z)
    Ue=add(Z,sub(mul(value,en),mul(root(1-value*value),J(en))))
    dmin=iv('.0051057893911894487378681867')
    b=iv('.005746')
    fixed={'+u':(u,H),'-u':(mul(-1,u),H),'+w':(w,H),'-w':(mul(-1,w),H),
           '+v':(v,H),'E':(mul(-1,q),H),'C':(P,H),
           'tilt':(mul(-1,add(v,mul(p,j))),H+p*r/3),
           'Balance108':(mul(-1,add(q,mul(b,J(q)))),H+b*(a-dmin))}
    return fixed, Z, Zb, Ue, Te

def scaled(m):
    return (iv(Q(m[0],K)),iv(Q(m[1],K)))

def real_gap(abc,n,h):
    m=scaled(abc)
    return (iv(Q(abc[2],K))-h).lo-sum(z.mag() for z in sub(m,n))

def right_line(fr,knots):
    x=iv(fr)
    need(0<fr<=Q(15897,100000) and fr*fr<=(1+fr*fr)*Q(".157")**2,'profile domain')
    i=next(k for k,(s,_) in enumerate(knots) if s>=fr)
    (b,c),(d,f)=knots[i-1:i+1]
    need(b<=fr<=d and b<d,'right range')
    price=iv(((d-fr)*c+(fr-b)*f)/(d-b))
    n=add(v,mul(x,j))
    return n,norm(n)+dot(n,N(a))-e*price

def anchor(knots):
    n,h=right_line(Q(15897,100000),knots)
    x,y=[floor(t,K) for t in n]
    c=ceil(h+n[0]+n[1],K)-x-y
    need(real_gap((x,y,c),n,h)>0,'right premise')
    return x,y,c

def propagation(abc,i,d,end,tilt):
    # Algebraic bracketing by integer square roots and exact rational coefficients.
    x,y,z=abc
    A,B,C=end
    a1,b1,c1=tilt
    need(i in range(5,596,5) and d==10**6,'join parameter')
    need((x,y)==(d*A-i*B,d*B+i*A),'join vector')
    den=A*b1-a1*B
    need(den!=0,'join singular')
    r0=Q(x*b1-y*a1,den)
    r1=Q(y*A-x*B,den)
    need(min(r0,r1)>0,'join cone')
    lhs=iv(z)-iv(r0*C+r1*c1)
    def mag(s,t):
        return root(iv(s*s+t*t))
    u=lhs+iv(r0)*mag(A,B)-mag(x,y)
    pos(u,'join offset')
    pos(1-u,'join excess')
    return u.lo//(K*d)

LOW=((0,0),(68,250),(70,274),(80,302),(90,330),(100,358),(110,374),
     (120,389),(130,410),(140,425),(150,440),(160,455),(170,480),(185,500))

def old_price(t,panels):
    need(0<=t<=Q('.080'),'old left')
    if 10000*t<195:
        return Q(max(z for n,z in LOW if 10000*t>=n),10**6)
    v0=2000*t
    q0=v0//1
    ans=[]
    for n in [q0-1,q0]:
        if 39<=n<=159 and n<=v0<=n+1:
            j0,c,h,*_=panels[n-39]
            need(j0==n,'old panel order')
            ans.append(Q(c+(v0-n)*(h-c),10**8))
    need(len(ans)>0,'old panel')
    return max(ans)

class Frame:
    def __init__(self,T,panels,knots,prices,tilt):
        self.T=T
        self.panels=panels
        self.knots=knots
        self.prices=prices
        self.end=anchor(knots)
        self.tilt=tilt
        self.planes,self.Z,self.Zb,self.Ue,self.Te=geometry(T)
        need(real_gap(tilt,*self.planes["tilt"])>0,'tilt premise')
    def check(self,row):
        need(type(row)is list and len(row)==4,'record')
        abc,tag,i,d=row
        need(type(abc)is list and len(abc)==3 and all(type(s)is int for s in abc)
             and abc[2]>0 and type(tag)is str and type(i)is type(d)is int and d>=0,'field')
        if tag=='extend214':
            gap=propagation(abc,i,d,self.end,self.tilt)
        elif tag in self.planes:
            need((i,d)==(0,1) if tag=='tilt' else d==0,'fixed metadata')
            gap=real_gap(abc,*self.planes[tag])
        elif tag in ('GIc','TeIe','HUe','UeTe'):
            need(d==0,'circle metadata')
            m=scaled(abc)
            if tag=='UeTe':
                pos(det(sub(self.Ue,self.Z),m),'left sector')
                pos(det(m,sub(self.Te,self.Zb)),'right sector')
                en=(-r,-H)
                # Preserve dependence on the same scalar in both coordinates.
                # The derivative is positive up to the rightmost allowed scalar.
                m0=H-iv(Q('.000294675103739018489922982450')-Q('1e-23'))-dot(en,self.Z)
                m1=Box(m0.hi,m0.hi)
                slope=dot(en,m)+m1*dot(J(en),m)/root(1-m1*m1)
                pos(-dot(J(en),m),'chord sign')
                pos(slope,'chord monotonicity')
                h=bmax(dot(m,self.Z)+m1*dot(en,m)-root(1-m1*m1)*dot(J(en),m),dot(m,self.Te))
            else:
                if tag=='HUe':
                    need(m[1].hi<=0,'lower orientation')
                    center=self.Z
                elif tag=='GIc':
                    need(det(P,m).hi<=0,'G orientation')
                    center=mul(-1,self.Z)
                else:
                    need(det(q,m).lo>=0,'T orientation')
                    center=self.Zb
                h=norm(m)+dot(m,center)
            gap=(iv(Q(abc[2],K))-h).lo
        else:
            need(d>0,'parameter')
            fr=Q(i,d)
            need((i,d)==(fr.numerator,fr.denominator),'primitive')
            if tag=='top':
                need(Q('-.022')<=fr<=Q('.008823'),'old top')
                m=add(self.T["n"],mul(iv(fr),self.T["t"]))
                h=norm(m)+dot(m,L(eta))
            elif tag=='top217':
                need(fr==Q('.0134'),'cut angle')
                m,h=top_line(self.T)
            elif tag=='left':
                fee=old_price(fr,self.panels)
                m=normal(iv(fr))
                h=1+dot(m,L(Da-iv(fee)))
            elif tag=='r216':
                m,h=right_line(fr,self.knots)
            elif tag in ('g216','g218'):
                index,rem=divmod(i*2000,d)
                need(rem==0 and index in self.prices,'unpriced direction')
                m,h=left_line(index,self.prices[index])
            else:raise ValueError(('unknown tag',tag))
            gap=real_gap(abc,m,h)
        need(gap>0,('support',tag,i,d,gap))
        return gap
