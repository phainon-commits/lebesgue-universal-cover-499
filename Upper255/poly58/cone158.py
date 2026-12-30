"""A symmetric nine-arc obstruction to any deeper auxiliary support at N(a)."""
from pathlib import Path
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parent))
from chord152 import (I,iv,span,H,O,r,V,W,N0,j,k,add,mul,sub,dot,det,J,turn,left,
                      A as A0,mag,lt,meet,check)
from rotate155 import middle,N,sq

a=iv(A0)
p,q=(middle(a)[i] for i in ('p','q'))
px,g=p[0],-p[1]
u=(iv(1),O)
eps=iv('.0001')/(a+r/3)
ratio=eps/(2*r)
BAND=span('.0051','.00511')


def geometry(d,h='.5003'):
    Z=add(N(a),mul(d,J(q)))
    mx=H-Z[0]
    my=(1-sq(mx)).root()
    D=Z[1]+my
    ca=1-g*d
    sa=(1-sq(ca)).root()
    b=a+px*d-sa
    B=N(b)
    X=add(B,V)
    M=(-H,D)
    P=(H,D)
    Q=add(Z,q)
    U=(O,iv(h))
    Y=left(X,U)
    A=H+eps*D-(1+ratio)*g*d
    G=(1+ratio)*(a+px*d)+(1-ratio)*b-(D+eps/2)
    R=H-eps*r/3
    # Derivatives in d.
    Dp=q[0]-q[1]*mx/my
    bp=px-g*ca/sa
    Ap=eps*Dp-(1+ratio)*g
    Gp=(1+ratio)*px+(1-ratio)*bp-Dp
    mag2=sq(A)+sq(G)
    residual=mag2-sq(R)
    speed=2*(A*Ap+G*Gp)
    return locals()

LO='.0051057893911894487378681867'
HI='.0051057893911894487378681868'
ROOT=span(LO,HI)


class Linear:
    """a+b cos(x)+c sin(x)."""
    __slots__=('a','b','c')

    def __init__(self,a,b,c):
        self.a,self.b,self.c=map(iv,(a,b,c))

    def __add__(self,R):
        return Linear(self.a+R.a,self.b+R.b,self.c+R.c)

    def __neg__(self):
        return Linear(-self.a,-self.b,-self.c)

    def __sub__(self,R):
        return self+(-R)

    def scale(self,x):
        return Linear(self.a*x,self.b*x,self.c*x)

    def shift(self,x):
        return Linear(self.a+x,self.b,self.c)

    def proof(self,l,r):
        lt(l,r,'interval order')
        a,b,c=self.a+self.b,2*self.c,self.a-self.b
        # Lower quadratic on a nonnegative interval. Use the full parabola
        # when a vertex might be interior, even if it lies just outside.
        floor=lambda v:I(v.l,v.l)
        a,b,c=map(floor,(a,b,c))
        lt(0,l,'nonnegative polynomial range')
        def val(t):
            return a+t*(b+t*c)
        if c.h<=0 or (b+2*c*l).l>=0 or (b+2*c*r).h<=0:
            return span(min_by_floor(val(l),val(r)),max_by_ceiling(val(l),val(r)))
        lt(0,c,'vertex')
        return a-sq(b)/(4*c)

    def contact(self,z):
        # The constant term at zero is known exactly in the two degeneracies.
        meet(0,self.a+self.b,'zero')
        return 2*self.c+span(0,z)*(self.a-self.b)

    def rep(self):
        return [s.rep() for s in (self.a,self.b,self.c)]


def min_by_floor(x,y):
    return x if x.l<y.l else y


def max_by_ceiling(x,y):
    return x if x.h>y.h else y


def profile(k,pt,arc=0):
    n=(u,V,W)[k]
    return (Linear(iv(arc)-H,dot(n,pt),-dot(J(n),pt)),
            Linear(O,dot(J(n),pt),dot(n,pt)))


def vector(n,s,y):
    return Linear(-H,dot(n,y),-s*dot(J(n),y))


def half(z):
    return z[1]/(1+z[0])


def conj(z):
    return z[0],-z[1]


def profile_list(d):
    f0=profile(0,d['M'],1)
    f1=profile(1,d['X'])
    f2=profile(2,(-d['X'][0],d['X'][1]))
    v1=profile(1,d['Z'],1)
    v2=profile(2,(-d['Y'][0],d['Y'][1]),1)
    e1=profile(1,d['P'])
    e2=profile(2,d['U'])
    return [(f0,f1,f2),(f0,v1,f2),(f0,v1,v2),(f0,v1,e2),(f0,e1,e2)]


def pull(F,i,s):
    def row(m):
        idx=((m-i) if s==1 else (3-m+i))%6
        f,t=F[idx%3]
        if idx>=3:
            f,t=-f,-t
        return f,t.scale(s)
    fx,_=row(0)
    fy,jy=row(1)
    fz,_=row(2)
    main=fy-fx-fz
    tilt=(-main+(fz-fx).scale(ratio)-jy.scale(eps)).shift(-eps*r/3)
    return fx,fz,main,tilt


def cut(F,i,s,n,y):
    fx,fz,_,_=pull(F,i,s)
    b=turn((u,V,W,mul(-1,u),mul(-1,V),mul(-1,W))[(-i)%6],n)
    return vector(b,s,y)-fx.scale(n[0]+n[1]/(2*r))-fz.scale(n[1]/r)

def audit(H0='.5003',elevation='.003',near='.0011',theta='.004',tail='.00025',
          cap='.000025',point='Z',d0=LO,d1=HI,angle='.1',vmin='.02'):
    tests={}
    def ck(name,x,lo=0):
        check(name not in tests,'duplicate '+name)
        lt(lo,x,name)
        tests[name]=x.rep()
    left0,right0=iv(d0),iv(d1)
    ck('initial order',left0,'.0051')
    ck('final order',iv('.00511')-right0)
    ck('bracket order',right0-left0)
    ck('left sign',geometry(left0)['residual'])
    ck('right sign',-geometry(right0)['residual'])
    ck('speed',-geometry(BAND)['speed'],'.94')
    E=span(left0,right0)
    D=geometry(E,H0)
    Z,X,Y,Q,U,P,M=[D[i] for i in 'Z X Y Q U P M'.split()]
    R,aa,gg,ca,sa=[D[i] for i in 'R A G ca sa'.split()]
    ck('positive R',R)
    ck('positive cos',aa)
    ck('positive sin',gg)
    ck('critical tangent',iv(angle)-gg/aa)
    ck('lower starting variation',D['D']-2*D['b'],vmin)
    angles=[sub(P,Z),q,sub(X,Z),V,sub(X,Y),sub(U,Y)]
    for i,n in enumerate(angles):
        meet(dot(n,n),1,'norm '+str(i))
        ck('positive component '+str(i),n[0])
        ck('positive rise '+str(i),n[1])
    for i,(n,m) in enumerate(zip(angles,angles[1:])):
        ck('circular order '+str(i),det(n,m))
    ck('angle above 30',angles[0][1]-H)
    meet(dot(q,Z),-H,'q level')
    meet(dot(V,X),H,'v level')
    # Charts for the six directions read after rotation by +x.
    a1=half((ca,sa))
    a2=half(turn(conj(V),angles[-2]))
    a3=half(turn(conj(V),angles[-1]))
    a4=half(turn(V,conj(angles[0])))
    a5=iv(2)-2*r
    chart=[O,a1,a2,a3,a4,a5]
    for j in range(5):
        ck('chart '+str(j),chart[j+1]-chart[j])
    meet(half(turn(V,conj(angles[2]))),a1,'onset')
    ck('critical zone lower',gg/(R+aa)-a1)
    ck('critical zone upper',a2-gg/(R+aa))
    ck('far starts',a2,'.1')
    ck('far tilt',iv(tail)-eps*r)
    ck('critical slope lower',gg/(R+aa)-iv(theta))
    ck('positive tilt ratio',ratio)
    rows=profile_list(D)
    z0,z1=iv(elevation),iv(near)
    ck('small window',a1-z0)
    ck('smaller window',z0-z1)
    ck('first window',z1)
    data={}
    for m,F in enumerate(rows):
        name='F'+str(m)
        fx,fy,fz=[p[0] for p in F]
        cost=fy-fx-fz
        if m>=2:
            ck(name,cost.shift(-iv(tail)).proof(chart[m],chart[m+1]))
        elif m==1:
            ck(name,cost.proof(a1,a2),cap)
        else:
            ck(name,cost.contact(a1))
        data[name]=cost.rep()
        # The other six placements fail by positivity of the v excess.
        for i in range(6):
            s=(-1)**i
            _,_,v,_=pull(F,i,s)
            for diff in (v-cost).rep():
                meet(0,span(*diff),'v sign')
    for i,(n,y) in enumerate(( (mul(-1,q),D[point]),(mul(-1,q),M),
                               (mul(-1,q),U),(p,M),(p,U),(p,Q) )):
        s=(-1)**(i+1)
        label='cut '+str(i)
        ex=cut(rows[0],i,s,n,y)
        b=z1 if i==4 else z0
        data[label]=ex.rep()
        if i in (0,5):
            ck(label,ex.contact(b))
        else:
            # proof of positivity up to the left endpoint separately via
            # the three Bernstein coefficients on [0,b].
            x0=ex.a+ex.b
            ck(label+' left',x0)
            ck(label+' center',x0+ex.c*b)
            ck(label+' right',x0+2*ex.c*b+(ex.a-ex.b)*sq(b))
        for m in (0,1):
            f=rows[m]
            _,_,v,t=pull(f,i,s)
            p0,p1,p2=[p[0] for p in f]
            for diff in (v+p1-p0-p2).rep():
                meet(0,span(*diff),'v opposite sign')
            name='tilt '+str(m)+' '+str(i)
            data[name]=t.rep()
            if m==1 and i==1:
                for diff in (t-Linear(R,-aa,-gg)).rep():
                    meet(0,span(*diff),'critical identity')
            else:
                ck(name,t.proof(b,a1) if not m else t.proof(a1,a2))
    # The second limit is isolated by a perturbation towards the downward triangle.
    ck('triangle raises q',dot(q,(H,r/3))-H,'.07')
    ck('first sector open',sa)
    ck('upper corner',U[1]-H)
    return dict(checks=tests,root=E.rep(),height=H0,charts=[x.rep() for x in chart],
                data=data,angle_tangent=(gg/aa).rep())


def run():
    result=audit()
    check(len(result['checks'])==76,'size')
    tests=(dict(H0='.5'),dict(H0='.55'),dict(elevation='.002'),dict(elevation='.029'),dict(near='.0015'),dict(near='.0007'),dict(theta='.05'),dict(tail='.0002'),dict(tail='.0053'),dict(cap='.000094'),dict(point='P'),dict(d0=HI, d1='.00510579'),dict(d1='.00510578939118944873786818669',d0='.0051057893'),dict(angle='.096'),dict(vmin='.022'))
    bad=['cut 2 left','chart 1','tilt 0 0','cut 1 right','cut 4 right','tilt 0 4',
         'critical slope lower','far tilt','F2','F1','zero','left sign','right sign',
         'critical tangent','lower starting variation']
    for case,why in zip(tests,bad,strict=True):
        try:
            audit(**case)
        except ValueError as exc:
            check(str(exc)==why,('wrong negative',why,str(exc)))
        else:
            raise ValueError(('accepted',case))
    return dict(status='PASS',rejected=bad,**result)


if __name__=='__main__':
    print(json.dumps(run(),sort_keys=True))
