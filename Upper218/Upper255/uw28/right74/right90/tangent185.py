"""A convex tangent certificate for the small double-contact branch."""
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
import importlib,sys,json
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import adjust
from right255 import middle,iv,r,half,sq,N,rot,dot,add,span

ANCHORS={150:3510,165:3800,180:4090,195:4370,210:4645,225:4910,
         240:5175,255:5430,270:5685,285:5930,300:6170}
UNIT=iv(1).l

def need(x,label):
    if not x:raise ValueError(label)

def at(x):
    return int(x.l*10**15//UNIT)

def verify(n,rows,rate='.74',anchor=None):
    need(type(n)is int and n in ANCHORS,'step')
    mod=importlib.import_module('right%d'%n)
    c=getattr(mod,'Design%d'%n)()
    need(Q(c.step)==Q(n,10**6) and Q(c.pad)==Q(c.taper)==0,'parent')
    need(type(rows)is list and len(rows)==10,'size')
    last=rows[-3:]
    pieces=[(iv(i),iv(j))for i,j in last]
    geom=middle()
    a,p,q=(geom[key]for key in ('a','p','q'))
    e=iv(c.step)
    beta=iv(c.rotation)
    D=iv(14 if n<=195 else '14.1' if n==210 else '14.3')
    chi=1/(r/3+a)
    G=q[1]/r
    S=q[0]+q[1]/(2*r)
    A=add(N(a),q)
    C=dot(q,add((iv(0),-a/r),rot(A)))
    gamma=-p[1]
    W=(1+60*e)/(2*a-4*e-iv('.024'))
    Wb=beta/(2*a-4*e-iv('.024'))
    k=iv('.413')
    hi=iv('.0234')
    b=iv(rate)*e
    need(0<iv(rate).l<=iv(rate).h<UNIT,'floor')
    need(0<beta.l and 0<G.l and 0<S.l and 0<gamma.l and 0<p[0].l and
         0<q[0].l and 0<q[1].l and (1-2*chi*e-D*e).l>0,'signs')
    need((C+2*a*S-4*e*S-hi).l>0 and (2*a-4*e-iv('.024')).l>0,'denominators')

    def floor(t,sig,ds):
        x=A[0]+half-q[1]*t+q[0]*sig
        y=(1-sq(x)).root()
        z=A[1]+q[0]*t+q[1]*sig-y
        dz=q[0]+q[1]*ds+(x/y)*(-q[1]+q[0]*ds)
        return z,dz

    def room(B,t,z,dz):
        den=2*a-2*B-z
        f=C+S*z+G*B-t
        T=beta*(G+f/den)-iv('.541')*sq(Wb)*e
        dT=beta*((S*dz-1)*den+f*dz)/sq(den)
        return T,dT

    def lam(B,t,z,dz):
        L,dL=room(B,t,z,dz)
        return (half*sq(t+p[0]*B)/e+L)/gamma,((t+p[0]*B)/e+dL)/gamma

    def n1(B,z):
        return (half+(z+a-B)/(2*r))/(2*a-2*B-z)

    zero=iv(0)
    xmin=A[0]+half-q[1]*hi
    xmax=A[0]+half+q[0]*2*gamma*e
    need(0<xmin.l<xmax.h<UNIT and (q[0]-q[1]*xmin/(1-sq(xmin)).root()).h<0,'disk range')
    bottom,top=iv('-.030'),iv('.024')
    need(floor(hi,zero,zero)[0].l>bottom.h and
         floor(zero,zero,zero)[0].h<top.l,'disk floor')
    need((G*(2*a-top)+2*(C+S*bottom-hi)).l>0,'room monotonicity')
    need(room(zero,hi,bottom,zero)[0].l>0 and
         room(2*e,zero,top,zero)[0].h<(2*gamma).l,'first update')
    need(floor(zero,e*room(b,zero,top,zero)[0],zero)[0].h<top.l,'second update')
    need((half+(a+bottom-2*e)/(2*r)).l>0 and
         (1+bottom*3/(2*r)).l>0 and n1(2*e,top).h<iv('2.61').l,'ratio')
    need(W.h<iv('4.52').l and chi.h<iv('2.42').l and
         (1/(2*a-top)).h<iv('4.52').l,'outer angle')
    # lambda >= lam(0,t,d(t,0)) >= tangent plus the retained square.
    u=iv('8.5')*e
    L,dL=lam(zero,u,*floor(u,zero,zero))
    lower=L-half*sq(dL)*gamma*e
    need(lower.l>iv(rate).h,'seed')

    val=ANCHORS[n] if anchor is None else anchor
    need(type(val)is int and 0<val<23400,'anchor')
    u=iv(Q(val,10**6))
    R,dR=room(b,u,*floor(u,zero,zero))
    z,dz=floor(u,e*R,e*dR)
    L,dL=lam(b,u,z,dz)
    h=n1(b,z)
    dh=dz*(h+half/r)/(2*a-2*b-z)
    w=(1-2*chi*e-D*e)/(2*a-z)
    dw=w*dz/(2*a-z)
    cen=half*(sq(chi)+sq(W))
    low=iv('.0116')
    high=iv('.157')
    left=low/(1-sq(low)).root()
    right=high/(1-sq(high)).root()
    need(right.h<iv('.160').l,'end')
    joins=[]
    for (y,p0),(Y,P0) in zip(pieces,pieces[1:]):
        need(y.h<Y.l and p0.l>P0.h,'pieces')
        joins.append((Y-y)/(p0-P0))
    X=[left,*joins,right]
    need(all(x.h<y.l for x,y in zip(X,X[1:])),'order')
    margins=[]
    for i,x in enumerate(X):
        y0,p0=pieces[min(i,2)]
        alpha=x-chi*e*(1+iv('2.61')*x)
        need(alpha.l>0,'coefficient')
        cost=1+alpha*L+x*(1-D*e)*h+e*chi*k*w
        cost-=e*(iv('.227')*sq(W)*x+cen*(1+sq(x)).root())+y0+p0*x
        derivative=alpha*dL+x*(1-D*e)*dh+e*chi*k*dw
        bound=cost-half*sq(derivative)*gamma*e/alpha
        need(bound.l>0,'original')
        margins.append(at(bound))
    return dict(step=n,seed=at(lower),anchor=val,speed=str(c.rotation),debit=at(D),
                last=last,margin=margins)

def active(n):
    mod=importlib.import_module('right%d'%n)
    return adjust.adjusted(n,mod.PROFILE)

def run():
    return [verify(n,active(n))for n in ANCHORS]

def controls():
    p=active(255)
    bad=[]
    cases=[
        ('step',lambda:verify(True,p)),
        ('size',lambda:verify(255,p[:-1])),
        ('floor',lambda:verify(255,p,'0')),
        ('seed',lambda:verify(255,p,'.80')),
        ('anchor',lambda:verify(255,p,anchor=True)),
        ('anchor',lambda:verify(255,p,anchor=0)),
        ('original',lambda:verify(255,p,anchor=20000)),
        ('pieces',lambda:verify(255,p[:-1]+[p[-2]])),
        ('order',lambda:verify(255,p[:-1]+[['.99720','3.282']])),
    ]
    for n in ANCHORS:
        cases.append(('original',lambda n=n:verify(n,importlib.import_module('right%d'%n).PROFILE)))
    for expected,test in cases:
        try:test()
        except ValueError as err:
            need(str(err)==expected,('mismatch',expected,str(err)))
            bad.append(expected)
        else:raise ValueError(('accepted',expected))
    return bad

if __name__=='__main__':
    proof=run()
    print(json.dumps(dict(status='PASS',step_count=len(proof),tests=sum(len(x['margin'])for x in proof),
                   scale=10**15,results=proof,rejected=controls()),sort_keys=True))
