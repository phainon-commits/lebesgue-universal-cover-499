"""Independent arithmetic for the 22 new G-band supports.
This module imports no search code or code from the first price checker.
Its only numerical library is the sealed 10^-66 interval module supports.py.
The old placement results (including ENDPOINT215) are geometric premises.
"""
from fractions import Fraction as Q
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
import json
import sys

PIN='24e8e0358e31ddf0936ff82d9be8a6d024c081362e1bf373301035e62cf3948d'
UNIT=10**8

def need(test,tag):
    if not test:
        raise ValueError(tag)

def load(upper):
    file=Path(upper).resolve()/'supports.py'
    need(sha256(file.read_bytes()).hexdigest()==PIN,'sealed geometry')
    spec=spec_from_file_location('sealed_wide_geometry',file)
    p=module_from_spec(spec)
    spec.loader.exec_module(p)
    need(p.S==10**66 and p.K==10**26,'scales')
    return p

def sq(x):
    return x*x

def pos(x,tag):
    need(x.l>0,tag)

class Audit:
    def __init__(self,p):
        self.p=p
        I=p.iv
        n,certificate=p.solve()
        b,c=(p.I(*box) for box in certificate['bounds'])
        self.b0,self.d0=b,p.D(c)
        self.U=U=p.meet(p.N(-b),p.L(self.d0))
        self.n,self.t=n,p.J(n)
        n0=p.vec(2,p.sub(p.mirror(U),(I(0),b+c)))
        self.S=p.mirror(n0)
        self.sd=n0[1]
        H=p.sub(p.L(c),(-p.H,self.d0))
        self.Bc=-n0[1]*H[1]/p.dot(H,p.k)
        need((p.dot(self.S,p.k)-self.sd).l<=0<=(p.dot(self.S,p.k)-self.sd).h,'sine')
        pos(self.sd,'positive sine')
        pos(self.Bc,'critical contact')
        pos(p.dot(self.S,p.w),'concave projection')
        self.Da=p.D(p.a)
        self.eta=p.a+I('.0006681')
        self.D=I('.00765')
        self.E=p.step
        self.eps=p.reduction
        self.b=I('.0304')
        self.z0=I('.000635')
        self.chi=I('2.054')
        self.floor=I('.00565')
        self.H=self.b+p.a-self.Da+I('.87')*self.E
        self.R=self.eps*(p.r/3-self.b)-3*sq(self.E)
        self.K=self.Bc+self.sd
        self.l=I('.0895')
        self.cap=I('.0095')
        self.old=self.endpoint('.008823')
        self.new=self.endpoint('.0134')
        pos(self.R-(self.H+self.chi*self.z0+I('.752')*self.D)*self.D,
            'original clipped start')
        pos(1-I('.563')*self.chi*sq(self.D)/self.R-I('.57'),
            'original unconstrained growth')
        pos(I('.563')-2*(I('.370')+p.H/I('.075'))*self.D,'original monotonicity')

    def minimum(self,*values):
        return self.p.I(min(x.l for x in values),min(x.h for x in values))

    def fade(self,x):
        return x.l*UNIT//self.p.S

    def normal(self,y):
        p=self.p
        return p.plus(p.vec((1-sq(y)).root(),p.w),p.vec(y,p.k))

    def endpoint(self,angle):
        p=self.p
        old=p.iv('.008823')
        l=p.iv(angle)
        m0=p.plus(self.n,p.vec(old,self.t))
        m=p.plus(self.n,p.vec(l,self.t))
        value=(1+sq(old)).root()+p.dot(m0,p.L(self.eta))+(l-old)*(p.dot(self.t,self.U)-p.iv('.00659'))
        pos(p.dot(m,p.k),'long orientation')
        return m,value

    def transfer(self,y,t,R,line):
        p=self.p
        if (y-t).l==0==(y-t).h:
            return R
        pos(y-t,'order')
        m,r=self.normal(y),self.normal(t)
        n,h=line
        # Work in Cartesian coordinates, independently of the first checker's w,k basis.
        det=p.cross(n,r)
        a,b=p.cross(n,m)/det,p.cross(m,r)/det
        pos(det,'determinant')
        pos(a,'arc weight')
        pos(b,'long weight')
        return (1+p.dot(m,p.L(self.Da))-a*(1+p.dot(r,p.L(self.Da-R)))-b*h)/y

    def projection(self,l):
        p=self.p
        m=self.normal(l-self.D)
        A=p.dot(self.S,m)
        L=(p.dot(self.S,self.normal(l))-A)/self.D
        G=p.dot(self.S,p.sub(p.plus(p.L(self.Da-self.z0),m),self.U))
        G+=self.sd*(self.b0-self.b)+self.Bc*(self.Da-self.z0-self.d0)
        V=p.cross(self.S,m)
        pos(A,'circle projection')
        pos(L,'secant slope')
        return A,L,G,sq(V)

    def original_positive(self,l):
        # The constants here are precisely those of EXTRA214 section 4.
        p=self.p
        I=p.iv
        A,L,G,V2=self.projection(l)
        h=self.H+I('.752')*self.D
        x=self.R/(h+self.chi*I('.0038'))
        T=I('.370')+p.H/l
        gain=I(0)
        for _ in range(6):
            alpha=1-self.chi*sq(x)*(I('.563')-gain-2*T*x)/self.R
            pos(alpha,'original slope')
            pos(1-alpha,'original cap')
            rate=self.K/(alpha*l)-1
            pos(rate,'original square denominator')
            budget=alpha*L*(1+A/rate)/self.K
            used=gain
            gain=I('.9999')*budget
        pos(budget-used,'original credit budget')
        margin=G-V2/(2*rate)
        pos(margin,'original positive part')
        return margin

    def right(self):
        p=self.p
        I=p.iv
        lo,hi,Z=self.l,I('.1'),self.cap
        gap=I('57')*self.E
        G=p.L(self.Da)
        A=p.mirror(p.q)
        pos(p.dot(A,p.k)-I('.527'),'right transverse')
        pos(I('.528')-p.dot(A,p.k),'right transverse upper')
        pos(p.dot(A,p.w)-I('.849'),'right axial')
        pos(I('.85')-p.dot(A,p.w),'right axial upper')
        pos(p.dot(A,p.plus(G,p.w))-I('.49984'),'right contact')
        pos(self.Da-I('.1280')-Z,'right exit')
        pos(self.Da-self.eta-Z,'ordinary exit')
        pos(lo-2*Z,'static derivative')
        factor=I('.527')-I('.85')*hi/(1+(1-sq(hi)).root())-Z-I('.528')*(2*Z/lo).root()
        pos(factor*lo-I('.00016')-I('.472')*gap,'static transfer')
        C=p.N(gap-p.a)
        m=p.sub(p.meet(C,G),G)
        n=p.sub(p.plus(G,m),C)
        # meet(C,G) is the left intersection on the directed chord C -> G.
        ell=p.dot(m,p.k)
        D0=p.cross(n,m)
        pos(ell,'lens sine')
        pos(lo-ell,'lens aperture')
        pos(D0-I('.5'),'lens orientation')
        for l in (lo,hi):
            pos(p.cross(n,self.normal(l)),'lens cone')
        a1=p.H+(p.a+self.Da+I('.001'))/(2*p.r)
        a2=2*p.a-self.Da-gap-I('.00135')
        W=I('3.84')
        fee=(W*p.dot(n,p.sub(p.vec(a1,p.j),p.vec(a2,p.v)))+I('.791')*self.E*sq(W))/(D0*(1-sq(hi)).root())
        pos(fee,'lens cost')
        pos(lo-ell-self.E*fee-Z,'lens derivative')
        pos((lo-ell)*((lo-ell)/2-self.E*fee)-Z*lo,'lens transfer')

    def static(self):
        p=self.p
        I=p.iv
        z=I('.1344')
        pos(I('.13355')-p.D(z),'second contact')
        pos(z-p.D(z),'no double failure')
        pos(self.d0-I('.13355'),'second chord')
        pos(I('.0012')-p.dot(self.n,p.k)*(I('.13355')-p.a),'second distance')
        pos(sq(I('.00642'))-sq(I('.0012'))-sq(I('.00085')),'second pose')
        cost=self.Da-z
        D=self.D
        T=I('.370')+p.H/I('.082')
        pos(I('.563')-2*T*D,'step growth')
        for v,x in ((I('.008'),I('.00085')),(I('.0042'),D)):
            pos(v+x*(I('.563')-T*x)-cost,'auxiliary price')
        return cost

    def reverse(self,l,R):
        # Independent minimization over the circular cap. The two endpoints
        # of the cap are compared using its angular center and chord.
        p=self.p
        I=p.iv
        c=self.Da-R
        t=I('.141346')-c
        pos(t,'reverse range')
        pos(1-l*t,'reverse projection')
        m=self.normal(l)
        A=p.dot(m,self.S)
        j=p.cross(self.S,m)
        C=self.K-l*A
        pos(A,'reverse angle')
        pos(C,'reverse orientation')
        G=p.dot(self.S,p.sub(p.plus(p.L(c),m),self.U))
        G+=self.sd*(self.b0-I('.0174'))+self.Bc*(c-self.d0)
        # The unrestricted maximum is also valid on every shortened arc.
        loss=((sq(C)+sq(l*j)).root()-C)/l
        margin=G-loss
        pos(margin,'reverse margin')
        return margin

    def small(self):
        p=self.p
        I=p.iv
        D,l,r=self.D,self.l,p.r
        A,R1,G,V2=self.projection(l)
        def correct(k,credit):
            pos(k,'positive slope')
            rate=self.K/(k*l)-1
            pos(rate,'square denominator')
            pos(k*R1*(1+A/rate)-self.K*credit,'rotation payment')
            return k*(G-V2/(2*rate))/self.K
        full=self.z0+D*(I('.563')-(I('.370')+p.H/l)*D)+correct(I(1),I(0))
        cm=self.Da-self.floor
        slope=(I('.75')+r*cm)*r/(1-sq(I('.75')+r*cm)).root()-p.H
        pos(slope-1,'tangent derivative')
        pos(self.R,'numerator')
        pos(self.H+self.chi*self.z0,'denominator')
        h=I('.752')
        T=h/r+D/6-(I('.75')/r+cm)*(p.H-sq(D)/24)
        nu=1/l+p.H/r
        pos(nu*h-p.H/r,'cutoff step')
        pos(nu*I('.999')-1/r,'two losses')
        pos(1-I('.999')-self.eps/(2*r),'first loss')
        pos(I('.87')*self.E-self.eps*(p.H-(cm+self.eta)/(2*r)),'mixed loss')
        pos(3*sq(self.E)-sq(self.eps)/2,'normal loss')
        pos(T,'quadratic')
        zeta=I('.08229')
        def slope0(z):
            return p.H+(self.Da-z-2*self.b-I('1.74')*self.E)/(2*r)
        g=slope0(self.floor)-zeta
        pos(g-2*T*D-nu*(self.H+self.chi*self.floor+2*h*D),'step growth')
        pos((g-3*T*D)*self.R-T*h*D*D*D,'convexity')
        z=I('.00412')
        H=self.H+self.chi*z
        # Direct quadratic formula and implicit differentiation.
        X=((sq(H)+4*h*self.R).root()-H)/(2*h)
        pos(X,'root')
        pos(D-X,'root bound')
        derivative=-self.chi*X/(H+2*h*X)
        alpha=1-X/(2*r)+derivative*(slope0(z)-zeta-2*T*X)
        pos(1-alpha,'step slope')
        f=z+self.R/r+X*(slope0(z)-T*X)+zeta*(D-X)
        paid=f-alpha*(z-self.z0)+correct(alpha,zeta)
        return full,paid

    def minimum_convex(self,maximum,sign,value):
        # sign(x) has the sign of the derivative. Callers prove
        # strict convexity on the whole interval before invoking this.
        p=self.p
        lo,hi=p.iv(0),maximum
        if sign(hi).h<=0:
            return value(hi)
        if sign(lo).l>=0:
            return value(lo)
        for _ in range(43):
            mid=(lo+hi)/2
            test=sign(mid)
            if test.h<0:
                lo=mid
            elif test.l>0:
                hi=mid
            else:
                break
        return value(p.I(lo.l,hi.h))

    def ordinary(self,l,m,t,d):
        p=self.p
        I=p.iv
        P=self.eps
        delta=self.Da-p.a
        F=P*(p.r/3-delta)
        U=p.H/I('1.054')
        values=[]
        for u,beta in ((-I('.25'),I(0)),(U,p.H/l)):
            # Preserve x^2/(x+P) here instead of doing polynomial division.
            coef=F+u*sq(P)
            C=t+beta
            pos(d*coef-C*sq(self.D+P)*(self.D+P),'strict ordinary convexity')
            def sign(x):
                return (m-2*C*x)*sq(x+P)+d*(u*x*(x+2*P)-F)
            def value(x):
                return x*(m-C*x)+d*(delta+(F+u*sq(x))/(x+P))
            values.append(self.minimum_convex(self.D,sign,value))
        return self.minimum(*values)

    def third(self,lam,gamma,boost):
        p=self.p
        I=p.iv
        b=p.H/p.r
        end=I('.0122')
        pos(lam,'third coefficient')
        pos(gamma-I('1.06')*lam,'third slack')
        pos((boost-lam)*(1-b*end)-I('2.26')*end*gamma,'third budget')
        t=b*lam+gamma/p.r
        W=I('.000355')
        delta=I('.99720')*self.E
        offset=self.Da-p.a+I('3.25')*self.E
        k=p.H+b*self.Da
        v=lam*delta
        c1=lam*offset-t*delta-gamma*W
        c2=gamma*(k-b*W)-lam*I('.337')-t*offset
        c3=gamma*(b*k-I('.216')*(1+b*end))+t*I('.337')
        pos(c2,'third linear term')
        pos(c3,'third quadratic term')
        pos(p.H-I('.1165')/p.r-b*W-2*I('.216')*end,'second segment')
        # Minimize v/s+c1+c2*s+c3*s^2. This interval contains the
        # whole first segment, including the switch to the second one.
        answer=self.minimum_convex(end,lambda s:sq(s)*(c2+2*c3*s)-v,
                                   lambda s:v/s+c1+s*(c2+c3*s))
        pos(answer,'third value')
        return answer

    def angle(self,i,high):
        p=self.p
        I=p.iv
        l=I(i)/2000
        if high:
            beta,omega=I('.61'),I('.25')
            tau=omega*I('.83')
        else:
            # All but the first row are at or above the last change of witness.
            j=max(0,180-i)
            def choose(a,b):
                return I(Q(j*a+(5-j)*b,5*10**7))
            beta=choose(6166678,6183611)
            omega=choose(3238624,3387605)
            dq=choose(468192,485908)
            tau=omega*choose(8316004,8313784)
        alpha=(1-sq(beta)).root()
        n=p.plus(p.vec(alpha,p.w),p.vec(beta,p.k))
        m=self.normal(l)
        L=p.dot(n,p.j)
        f=p.dot(n,m)
        g=p.cross(n,m)
        den=1-tau*l
        for q in (beta,omega,tau,1-beta,1-omega,1-tau,L-I('.25'),
                  p.dot(n,p.v),den,1-omega*l,g):
            pos(q,'projection')
        const=omega*(-1-alpha/4+beta*(p.r/2+self.Da))
        G=const+omega*f/den-l*(sq(omega)+sq(tau))/(2*den)
        M=I('.563')-omega*g/den
        T=I('.370')+omega*f/(2*den)
        S=self.chi*self.D/(self.D+self.eps)
        if high:
            dq=omega*L
            gain=1-omega*beta-S*dq
            pos(gain,'high projection')
            cost=gain*self.floor
        else:
            pos(dq,'positive multiplier')
            pos(1-dq,'upper multiplier')
            lam=omega*L-dq
            gamma=1-omega*beta-lam-S*dq
            boost=1-self.D/l-omega*beta
            pos(boost*l-I('.0122')*(1+omega*l),'transverse')
            cost=self.third(lam,gamma,boost)
        return G+cost+self.ordinary(l,M,T,dq)

    def run(self,extended=True):
        p=self.p
        I=p.iv
        self.right()
        price=self.static()
        positivity=min((self.fade(self.original_positive(I(i)/2000)),i)
                       for i in range(150,201))
        full,interior=self.small()
        direct=self.minimum(full,interior)
        branch=self.new if extended else self.old
        rows={}
        for i in range(179,201):
            l=I(i)/2000
            limits=(self.angle(i,False),self.transfer(l,self.l,direct,branch),
                    self.angle(i,True),self.transfer(l,I('.082'),price,self.old))
            caps=tuple(map(self.fade,limits))
            z=min(950000,*caps)
            need(z>0,'nonpositive price')
            margin=self.reverse(l,I(z)/UNIT)
            rows[i]=(z,*caps,self.fade(margin))
        return dict(extra_positive=positivity,full=self.fade(full),
                    interior=self.fade(interior),rows=rows)

def approve(report,prices):
    """Assert every proposed 1e-8 price has independent mathematical support."""
    need(type(prices) is dict and len(prices)==22,'price count')
    need(all(type(i) is int for i in prices) and sorted(prices)==list(range(179,201)),
         'price domain')
    for i,z in prices.items():
        need(type(z) is int and 0<z<=950000,'price integer or cap')
        need(z<=report['rows'][i][0],('price exceeds independent proof',i))

def verify(upper,prices=None,*,extended=True):
    report=Audit(load(upper)).run(extended)
    if prices is not None:
        approve(report,prices)
    return report

if __name__=='__main__':
    if len(sys.argv)>1:
        parent=Path(sys.argv[1])
    else:
        [parent]=(Path(__file__).resolve().parents[3]/'outputs').glob('Lebesgue-*499*41249*/Upper255')
    print(json.dumps(verify(parent),sort_keys=True))
