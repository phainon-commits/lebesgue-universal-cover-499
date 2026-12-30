"""Local sensitivity certificate for the curved construction in PROOF.md.
Only Python standard library. Arithmetic comparisons use rational enclosures.
Coordinate indices are |TR|, b0, c0, epsilon. For Gamma only, index 3 means lambda.
"""
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
from hashlib import sha256
import json
import sys

ROOT=Path(__file__).resolve().parent
BASE=ROOT/"source"
if not BASE.is_dir(): BASE=ROOT.parents[1]/"outputs"/"Lebesgue-cover"
if not BASE.is_dir(): BASE=ROOT.parent/"Lebesgue-cover"
def require(ok,msg):
    if not ok: raise ValueError(msg)
def digest(p):return sha256(p.read_bytes()).hexdigest()
PINS={"check.py":"349fb76c62254a6d3f79d1102d5e2de857ceddf0b1f88c1f7a146651bb48e51a",
      "geometry.py":"94c7e2fea204a5af37e06d7b874b6c89ab6d3a885b63ebd9011b17687e011800",
      "new_geometry.py":"a9f69d73ef2bfd8394b82ef4da7ceeb454468aa7d86c92bef1791bf83a6fed2f",
      "explore.py":"efe8c5662fd3c24618bce6bc3ab08e1518bceeed84c56a82bbc638c9a1684941",
      "area.py":"b154f2debf11894d90b692afff8820b298636368c8a8bcf8aeb053eb036a1dbe",
      "certificate.json":"2eab5fa2bca103b134abea3d11ca968acb19843866bce7c186feaade3b392efb",
      "PROOF.md":"1ae216ee04e8b5f748ce34380ea0d1138928c2f35fb01363662a5e908782f387",
      "polygon.json":"022a058a19bdd8add01a1e5d143788d7f1ab93de4ab5f45cf5969d4289b871d0"}
for f,h in PINS.items():require(digest(BASE/f)==h,'input changed '+f)
sys.path.insert(0,str(BASE))
import area
require(Path(area.__file__).resolve()==(BASE/'area.py').resolve(),'wrong area module')
params={k:F(x) for k,x in json.loads((BASE/'certificate.json').read_bytes())['parameters'].items()}
NAMES=('a','b0','c0','epsilon')
original=tuple(params[s] for s in NAMES)
tuned=json.loads((ROOT/'candidate.json').read_bytes())
center=tuple(F(tuned[s]) for s in NAMES)
S=10**37
def ce(n,d):return -((-n)//d)
class I:
    __slots__=('l','h')
    def __init__(self,l,h):
        if l>h:raise ValueError('backwards interval')
        self.l,self.h=l,h
    def __add__(a,b):
        if isinstance(b,J):return NotImplemented
        b=iv(b)
        return I(a.l+b.l,a.h+b.h)
    __radd__=__add__
    def __neg__(a):return I(-a.h,-a.l)
    def __sub__(a,b):
        if isinstance(b,J):return NotImplemented
        b=iv(b)
        return I(a.l-b.h,a.h-b.l)
    def __rsub__(a,b):return -a+b
    def __mul__(a,b):
        if isinstance(b,J):return NotImplemented
        if isinstance(b,int):
            if b>=0:return I(a.l*b,a.h*b)
            return I(a.h*b,a.l*b)
        b=iv(b)
        if a.l==a.h==0 or b.l==b.h==0:return O
        v=a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h
        return I(min(v)//S,ce(max(v),S))
    __rmul__=__mul__
    def inv(a):
        if a.l<=0<=a.h:raise ValueError('zero in reciprocal')
        return I(S*S//a.h,ce(S*S,a.l))
    def __truediv__(a,b):
        if isinstance(b,J):return NotImplemented
        if isinstance(b,int) and b>0:return I(a.l//b,ce(a.h,b))
        return a*iv(b).inv()
    def __rtruediv__(a,b):return a.inv()*b
    def root(a):
        require(a.l>0,'strictly positive radicand required')
        h=isqrt(a.h*S)
        return I(isqrt(a.l*S),h+(h*h!=a.h*S))
    def rep(a):
        def fmt(n):return ('-' if n<0 else '')+str(abs(n)//S)+'.'+str(abs(n)%S).zfill(37)
        return [fmt(a.l),fmt(a.h)]
    def __repr__(a):return '[%.11g, %.11g]'%(a.l/S,a.h/S)
    def ab(a):return I(0,max(abs(a.l),abs(a.h)))
def iv(x):
    if type(x) is I:return x
    if type(x) is int:return I(x*S,x*S)
    x=F(x)
    return I(x.numerator*S//x.denominator,ce(x.numerator*S,x.denominator))
def span(a,b):return I(iv(a).l,iv(b).h)
O=iv(0)
ONE=iv(1)
inds=range(4)
pairs=tuple((i,j) for i in inds for j in inds if j>=i)
ix={(i,j):i0 for i0,(i,j) in enumerate(pairs)}
ix.update({(j,i):ix[i,j] for i,j in pairs})

class J:
    """Dense degree-2 jet, with the actual Hessian in upper triangular order."""
    __slots__=('v','d','h')
    def __init__(self,v,d=(O,)*4,h=(O,)*10):
        self.v,self.d,self.h=iv(v),d,h
    def __neg__(a):return J(-a.v,tuple(-x for x in a.d),tuple(-x for x in a.h))
    def __add__(a,b):
        if not isinstance(b,J):return J(a.v+b,a.d,a.h)
        return J(a.v+b.v,tuple(x+y for x,y in zip(a.d,b.d)),tuple(x+y for x,y in zip(a.h,b.h)))
    __radd__=__add__
    def __sub__(a,b):return a+(-b)
    def __rsub__(a,b):return -a+b
    def __mul__(a,b):
        if not isinstance(b,J):return J(a.v*b,tuple(x*b for x in a.d),tuple(x*b for x in a.h))
        return J(a.v*b.v,tuple(x*b.v+y*a.v for x,y in zip(a.d,b.d)),
                 tuple(a.h[k]*b.v+b.h[k]*a.v+a.d[i]*b.d[j]+a.d[j]*b.d[i] for k,(i,j) in enumerate(pairs)))
    __rmul__=__mul__
    def map(a,v,d,h):
        return J(v,tuple(d*x for x in a.d),tuple(d*a.h[k]+h*a.d[i]*a.d[j] for k,(i,j) in enumerate(pairs)))
    def inv(a):
        i=a.v.inv()
        return a.map(i,-i*i,2*i*i*i)
    def root(a):
        r=a.v.root()
        g=1/(2*r)
        return a.map(r,g,-g/(2*a.v))
    def __truediv__(a,b):
        if isinstance(b,J):return a*b.inv()
        return a*iv(b).inv()
    def __rtruediv__(a,b):return a.inv()*b
    def __repr__(a):return repr(a.v)
def var(x,i):return J(x,tuple(ONE if i==k else O for k in inds))
def add(x,y):return x[0]+y[0],x[1]+y[1]
def sub(x,y):return x[0]-y[0],x[1]-y[1]
def mul(a,x):return a*x[0],a*x[1]
def dot(x,y):return x[0]*y[0]+x[1]*y[1]
def det(x,y):return x[0]*y[1]-x[1]*y[0]
def rot(x):return -x[1],x[0]
def turn(g,x):return add(mul(g[0],x),mul(g[1],rot(x)))
def mirror(x):return sub(mul(2*dot(v,x),v),x)
def sq(x):return x*x
def norm(x):return dot(x,x)
def meet(x,y):
    z=sub(y,x)
    return add(mul(half,add(x,y)),mul((1/norm(z)-half*half).root(),rot(z)))
half=ONE/2
r=iv(3).root()/2
u,v,w=(ONE,O),(half,r),(-half,r)
e,f=(-r,-half),(-r,half)
j,k=rot(v),mul(-1,rot(w))
def N(b):return add(mul(-half,v),mul(b,j))
def L(c):return add(mul(-half,w),mul(c,k))
def D(c):return (c-r)/2+(1-sq(3*half/2+r*c)).root()
def circle(q):return (1-q*q)/(1+q*q),(2*q)/(1+q*q)
def harmonic(coeff):
    x,y=coeff((ONE,O)),coeff((O,ONE))
    return (x*x+y*y).root()-half

def lower(a,E):
    p=circle(-2*a)
    q=turn(v,p)
    n=mirror(q)
    Z,Zb=(half,-a),add(N(-a),v)
    R0=mul(-half/dot(p,f),f)
    s0=(1-sq(half-R0[0])).root()-R0[1]
    m=half-E-dot(e,Z)
    radial=sub(mul(m,e),mul((1-m*m).root(),rot(e)))
    U=add(Z,radial)
    T=meet((half,-s0),Zb)
    zeta=dot(e,T)-half
    delta=mul(2*E/(E+zeta),sub(T,U))
    kap=sq(det(e,delta))/(4*E)
    end=(1+kap)/(1+2*kap)
    ux=sq(radial[1])/(1-radial[0])
    tx=sq(T[1]+s0)/(1+half-T[0])
    x=ux+end*(2*E/(E+zeta))*(tx-ux)
    d=U[1]+end*delta[1]+(x*(2-x)).root()
    Nd=N(d)
    sh=half-dot(n,Nd)
    qm=det(n,Nd)-(1-sh*sh).root()
    Y=add(mul(half,n),mul(qm,rot(n)))
    P=meet(U,Nd)
    def intercept(g):
        return dot(turn(g,(O,ONE)),Y)-dot(turn(g,(r,half)),P)-dot(turn(g,f),Z)
    ceiling=harmonic(intercept)
    return ceiling,U,T,Z,Zb,p,q

def positive(x,label):
    require((x.v if type(x) is J else x).l>0,label)
def top(h,b,c):
    R=meet(N(b),L(c))
    U=meet(N(-b),L(D(c)))
    y=dot(k,sub(R,L(c)))
    positive(h,'h')
    positive(y,'R-L branch')
    positive(dot(j,sub(R,N(b))),'R-N branch')
    w2=h*h
    a=c-w2/((y*y+w2).root()+y)
    Q=L(a)
    span0=sub(R,Q)
    step=mul(-1/(1+w2),add(mul(w2,span0),mul(h,rot(span0))))
    T=add(R,step)
    positive(dot(k,sub(T,Q)),'T-Q branch')
    margin=-dot(sub(T,Q),sub(U,R))
    def phi(g):
        return dot(turn(g,u),mirror(U))-dot(turn(g,v),N(b))+dot(turn(g,w),L(c))
    dual=harmonic(phi)
    def gamma(t):
        z=add(R,mul(t,step))
        X=sub(R,N(b))
        b1=b+t*(2*dot(X,step)+t*w2)/(dot(j,sub(z,N(b)))+(1-sq(half+dot(v,z))).root())
        c1=a+w2*sq(1-t)/(dot(k,sub(z,Q))+(1-sq(half+dot(w,z))).root())
        return meet(N(-b1),L(D(c1)))
    return a,dual,margin,R,U,Q,T,gamma

def circle_area(s):
    """(arcsin(s)-s)/2 for a positive acute arc. Require the given domain."""
    v=s.v
    require(v.l>0 and v.h<S//2,'wrong arc branch')
    d=(1-v*v).root()
    q=v*v
    term=v
    total=O
    for m in range(1,16):
        term=term*q*(2*m-1)/(2*m)
        total=total+term/(2*m+1)
    rem=v
    for _ in range(5):rem=rem*rem
    err=rem*v/(1-q)
    return s.map((total+I(0,err.h))/2,(1/d-1)/2,v/(2*d*d*d))
def boundary(z):
    h,b,c,E=[var(x,i) for i,x in enumerate(z)]
    a,dual,margin,R,U,Q,T,gamma=top(h,b,c)
    cap,Ue,Te,Z,Zb,p,q=lower(a,E)
    Fpt,H=(-half,r/3),(-half,-a)
    Ie,Ic=sub(Zb,q),add((-half,a),p)
    Dpt,G=(O,-2*r/3),L(D(a))
    B,Pr,Ipt=(half,r/3),add(N(a),v),meet(N(a),L(a))
    V,Pl=gamma(1),add(G,w)
    chain=[Fpt,H,Ue,Te,Ie,N(a),Dpt,G,Ic,Z,B,Pr,Ipt,T,R,U,V,Pl,Fpt]
    ctr={1:Z,3:Zb,7:(-half,a),11:N(a),12:Q,16:G}
    return chain,ctr,gamma,U,(dual,margin,cap)

def smooth(z):
    chain,ctr,gamma,U,conds=boundary(z)
    A=sum(det(x,y) for x,y in zip(chain,chain[1:]))/2
    for i,o in ctr.items():
        x,y=sub(chain[i],o),sub(chain[i+1],o)
        require(dot(x,y).v.l>0,'non-acute arc')
        A=A+circle_area(det(x,y))
    return A,conds,lambda t:sub(gamma(t),U)
def hcurve(g,n):
    # For X=Gamma(t)-U the area correction is (1/2) integral det(X,X_t).
    # Integrate by parts once for the first variation, differentiate again
    # and symmetrize to keep the mixed derivatives of total order <= 2.
    def val(z):return z[0].v,z[1].v
    def di(z,i):return z[0].d[i],z[1].d[i]
    def dij(z,i,j):return z[0].h[ix[i,j]],z[1].h[ix[i,j]]
    v1=g(1)
    H=[det(val(v1),dij(v1,i,j))/2 if j<3 else O for i,j in pairs]
    for m in range(n):
        v0=g(var(span(F(m,n),F(m+1,n)),3))
        for idx,(i,j) in enumerate(pairs):
            if j<3:
                H[idx]=H[idx]+(det(dij(v0,i,j),di(v0,3))+
                    (det(di(v0,i),dij(v0,j,3))+det(di(v0,j),dij(v0,i,3)))/2)/n
    return H

def h_of(a,b,c):
    Y=dot(k,sub(meet(N(b),L(c)),L(c)))
    positive(Y,'h inverse Y')
    positive(c-a,'h inverse c-a')
    return ((c-a)*(2*Y+(c-a))).root()

p0=(h_of(*map(iv,center[:3])),*map(iv,center[1:]))
zold=(h_of(*map(iv,original[:3])),*map(iv,original[1:]))
def enlarge(radii):return [z+span(-F(d),F(d)) for z,d in zip(p0,radii)]

def full_area(z):
    h,b,c,E=z
    a=top(h,b,c)[0]
    def cv(y):
        t=area.SCALE
        return area.Interval(y.l*t//S,ce(y.h*t,S))
    p={k:cv(y) for k,y in zip(NAMES,(a,b,c,E))}
    v,details=area.verify(p,256,8,p['epsilon'])
    return I(v.lo*S//area.SCALE,ce(v.hi*S,area.SCALE))
def getvalues():
    e0=full_area(p0)
    samples=[]
    step=iv('1e-12')
    require(step.l==step.h>0, "inexact step")
    for i in range(3):
        z=list(p0)
        z[i]+=step
        samples.append(full_area(z))
    return e0,step,samples
def gradients(A,m,H,values):
    e0,step,samples=values
    grad=[(s-e0)/step-step*H[ix[i,i]]/2 for i,s in enumerate(samples)]+[A.d[3]]
    l2=grad[3]/m[2].d[3]
    l1=(grad[0]-l2*m[2].d[0])/m[1].d[0]
    l0=(grad[2]-l2*m[2].d[2]-l1*m[1].d[2])/m[0].d[2]
    mult=[l0,l1,l2]
    residual=[gr-sum(q*c.d[i] for q,c in zip(mult,m)) for i,gr in enumerate(grad)]
    return grad,mult,residual
def hessian(w,n):
    A,m,g=smooth(enlarge(w))
    return [x+y for x,y in zip(A.h,hcurve(g,n))],m
def tangent(m):
    t=-m[0].d[1]/m[0].d[2]
    s=-(m[1].d[1]+t*m[1].d[2])/m[1].d[0]
    p=-(m[2].d[1]+t*m[2].d[2]+s*m[2].d[0])/m[2].d[3]
    return [s,ONE,t,p]

def mean_gradient(m,mwide,width):
    return [m.d[i]+sum(mwide.h[ix[i,j]]*span(-w,w) for j,w in enumerate(width))/2 for i in inds]
def sc(x,y):return sum(a*b for a,b in zip(x,y))
def quad(h,x,y):
    return sum(x[i]*y[j]*h[ix[i,j]] for i in inds for j in inds)
def add_certificate(m,wide,ww,H,mult,resid,weights,verbose=False):
    # For displacement d, m(z+d)-m(z)=G*d by integration along the line.
    # On m(z+d)>=0 and K*m(z+d)<=lambda:
    # lambda*m(z+d)>=K*(G*d)^2 - K*m(z)^2, since m(z)>=0.
    vec=[[iv(int(i==s)) for i in inds] for s in (0,2,3)]+[tangent(m)]
    gd=[mean_gradient(base,s,ww) for base,s in zip(m,wide)]
    upper=[base.v+sc(gs,[span(-w,w) for w in ww]) for base,gs in zip(m,gd)]
    if verbose:print('upper',upper,'ratios',[l/(I(t.h,t.h)) for l,t in zip(mult,upper)])
    for lam,t,K,mi in zip(mult,upper,weights,m):
        require(K>=0 and mi.v.l>0 and lam.l>0 and (lam-t*K).l>=0,'penalty out of range')
    h=[v-sum(l*mi.h[j] for l,mi in zip(mult,wide)) for j,v in enumerate(H)]
    M=[[quad(h,x,y)+sum(2*K*sc(x,q)*sc(y,q) for K,q in zip(weights,gd)) for y in vec] for x in vec]
    b=[sc(x,resid) for x in vec]
    if verbose:
        for row in M:print('q',row)
        print("r",b)
    cost=sum(l*mi.v+K*mi.v*mi.v for l,K,mi in zip(mult,weights,m))
    pivots=[]
    for t in inds:
        d=M[t][t]
        if verbose:print('pivot',t,d,'res',b[t])
        require(d.l>0,'Hessian test failed '+str(t))
        pivots.append(d)
        cost+=b[t].ab()*b[t].ab()/(2*d)
        for i in range(t+1,4):
            b[i]=b[i]-b[t]*M[i][t]/d
            for j in range(t+1,4):M[i][j]=M[i][j]-M[i][t]*M[t][j]/d
    return cost,pivots,upper
def combined(w,n,weights,verbose=False):
    values=getvalues()
    ww=list(map(F,w))
    require(len(ww)==4 and all(x>F('1e-12') for x in ww) and n>0 and len(weights)==3,'bad box')
    K=list(map(F,weights))
    A,m,g=smooth(p0)
    H,wide=hessian(ww,n)
    grad,mult,residual=gradients(A,m,H,values)
    return add_certificate(m,wide,ww,H,mult,residual,K,verbose)

def hshape(chain,ctr,gamma,n):
    def val(z):return tuple(x.v if type(x) is J else x for x in z)
    def di(z,i):return tuple(x.d[i] if type(x) is J else O for x in z)
    def dij(z,i,j):return tuple(x.h[ix[i,j]] if type(x) is J else O for x in z)
    HH=[O]*10
    # First variation of a closed curve is integral det(X_i, X_t).
    for l,(s,t) in enumerate(zip(chain,chain[1:])):
        if l==15:continue
        X=ctr[l] if l in ctr else mul(half,add(s,t))
        D=sub(t,s)
        for idx,(i,j) in enumerate(pairs):
            HH[idx]+=det(dij(X,i,j),val(D))+(det(di(X,i),di(D,j))+det(di(X,j),di(D,i)))/2
    for m in range(n):
        Z=gamma(var(span(F(m,n),F(m+1,n)),3))
        for idx,(i,j) in enumerate(pairs):
            if j<3:
                HH[idx]+=(det(dij(Z,i,j),di(Z,3))+
                    (det(di(Z,i),dij(Z,j,3))+det(di(Z,j),dij(Z,i,3)))/2)/n
    return HH
def shape(z,n):
    chain,ctr,gamma,U,conds=boundary(z)
    for idx,o in ctr.items():
        x,y=sub(chain[idx],o),sub(chain[idx+1],o)
        positive(dot(x,y),'nonacute arc')
        positive(det(x,y),'arc orientation')
    return hshape(chain,ctr,gamma,n),conds

def hull(xs):
    return I(min(y.l for y in xs),max(y.h for y in xs))
def hull_J(xs):
    return J(hull([y.v for y in xs]),tuple(hull([y.d[i] for y in xs]) for i in inds),
             tuple(hull([y.h[i] for y in xs]) for i in range(10)))
def fields(ww,n,split):
    require(split>=1 and n>=1,'empty subdivision')
    boxes=[]
    for l in range(split):
        z=enlarge(ww)
        z[0]=p0[0]+span(ww[0]*(2*l-split)/split,ww[0]*(2*l+2-split)/split)
        boxes.append(shape(z,n))
    H=[hull([box[0][i] for box in boxes]) for i in range(10)]
    M=[hull_J([box[1][i] for box in boxes]) for i in range(3)]
    return H,M
