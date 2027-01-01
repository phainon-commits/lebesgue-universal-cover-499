"""Additional singleton G supports at 150 <= i <= 200, ell=i/2000.
Standalone outward interval verifier. Input is a certified Upper255 tree.
See EXTRA214.zh.md for changes to both sides of the placement proof.
"""
from pathlib import Path
import sys,json
from fractions import Fraction
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from reverse214 import reverse, api, baseline, lookup, require, SCALE, UNIT
RIGHT = Path('uw28/right74/right90')

# beta, omega, d_q, tau/omega, all with denominator 10^7.
# Select a witness by rational interpolation. Its validity is checked afresh.
ANCHORS = (
    (150,6069724,2499333,376064,8333439),
    (155,6090894,2644430,394665,8329052),
    (160,6111135,2791560,413277,8325128),
    (165,6130485,2940033,431792,8321656),
    (170,6148980,3089266,450130,8318622),
    (175,6166678,3238624,468192,8316004),
    (180,6183611,3387605,485908,8313784),
    (200,6183611,3387605,485908,8313784),
)

def witness(a,i):
    for low,high in zip(ANCHORS,ANCHORS[1:]):
        if low[0]<=i<=high[0]:
            return tuple(a.iv(Fraction((high[0]-i)*x+(i-low[0])*y,(high[0]-low[0])*SCALE))
                         for x,y in zip(low[1:],high[1:],strict=True))
    raise ValueError('witness range')

def pos(x,tag):
    require(x.l>0,tag)

def screen_right(upper):
    root = upper/RIGHT
    sys.path.insert(0,str(root))
    import joint255 as j
    require(Path(j.__file__).resolve()==root/'joint255.py','joint parent')
    report = j.verify(outer='.100')
    require(len(report['panels'])==13,'right panels')
    iv = j.iv
    l,h,z = iv('.075'),iv('.100'),iv('.008')
    geo = j.middle()
    a=geo['a']
    Da=j.D(a)
    reach=iv(57)*iv('.000255')
    gap=Da-iv('.1280')-z
    pos(gap,'direct upper')
    pos(Da-a-iv('.0006681')-z,'direct ordinary')
    pos(l-2*z,'static range')
    factor=iv('.527')-iv('.85')*h/(1+(1-j.sq(h)).root())-z-iv('.528')*(2*z/l).root()
    pos(factor,'static factor')
    pos(l*factor-iv('.00016')-iv('.472')*reach,'static threshold')
    V=j.sub(j.L(Da),j.N(reach-a))
    m0=j.add(j.mul(-j.half,V),j.mul((1/j.dot(V,V)-iv('.25')).root(),j.rot(V)))
    n0=j.add(V,m0)
    ell0=j.dot(m0,j.k)
    D0=j.det(n0,m0)
    pos(D0-iv('.5'),'cone orientation')
    J=j.half+(a+Da+iv('.001'))/(2*j.r)
    K=2*a-Da-reach-iv('.00135')
    W=iv('3.84')
    charge=(W*(J*j.dot(n0,j.j)-K*j.dot(n0,j.v))+iv('.791')*iv('.000255')*j.sq(W))/((1-j.sq(h)).root()*D0)
    d=l-ell0
    pos(d-iv('.000255')*charge-z,'cone derivative')
    pos(j.sq(d)/2-iv('.000255')*charge*d-z*l,'cone threshold')
    return len(report['panels'])

def screen(a,M):
    a.screen(M)
    iv,sq=a.iv,a.sq
    cmin,dmax,cap=iv('.1344'),iv('.13355'),iv('.008')
    pos(M.Da-cap-cmin,'failure height')
    pos(dmax-a.D(cmin),'failure other contact')
    pos(cmin-dmax,'two failures')
    pos(M.d0-dmax,'second pose')
    pos(cmin-M.eta,'swapped contact')
    pos(iv('.0012')-a.dot(M.n,a.k)*(dmax-M.a),'second rho')
    pos(sq(iv('.00642'))-sq(iv('.00085'))-sq(iv('.0012')),'second distance')
    pos(M.Da-iv('.1280')-cap,'terminal height')
    pos(-a.Dprime(cmin)-1,'contact derivative')
    H=a.sub(a.L(cmin),(-a.half,a.D(cmin)))
    pos(a.dot(H,a.k)-iv('.48'),'contact tangent')
    D=a.CAP
    T=a.T0+a.half/iv('.075')
    pos(a.M0-2*T*D,'projection growth')
    pos(a.M0-3*T*D,'small convexity')
    z0,s0=iv('.0042'),iv('.00890')
    pos(z0+a.M0*D-T*sq(D)-cap,'full step cost')
    pos(iv('.970')*a.E-iv('.021')*s0-iv('.75015')*sq(s0),'third lower angle')
    pos((a.half+(M.Da-z0-iv('.078'))/(2*a.r))*s0-z0-a.W-iv('1.347')*sq(s0),'full step excluded')
    pos(a.half-2*iv('1.347')*a.THIRD,'third monotone')

def projection(a,M,l,beta,omega,tau):
    iv,sq=a.iv,a.sq
    a.inside(beta,0,1,'second direction')
    a.inside(omega,0,1,'positive scale')
    a.inside(tau,0,1,'tangent price')
    alpha=(1-sq(beta)).root()
    L=a.r*alpha-beta/2
    pos(L-iv('.25'),'second transverse')
    pos(a.half*alpha+a.r*beta,'second axial')
    den=1-tau*l
    pos(den,'tangent denominator')
    pos(1-omega*l,'residual length')
    f=alpha*(1-sq(l)).root()+beta*l
    g=beta*(1-sq(l)).root()-alpha*l
    pos(g,'positive sine')
    G=omega*(-1-alpha/4+beta*(a.r/2+M.Da))+(omega*f-(sq(omega)+sq(tau))*l/2)/den
    m=a.M0-omega*g/den
    T=a.T0+omega*f/(2*den)
    return G,m,T,L

def ordinary(a,M,l,m,T,dq):
    p=a.E/(M.a+a.r/3)
    D=M.Da-M.a
    Q=p*(a.r/3-D)
    u=a.half/a.SIGMA
    x0=a.ordinary_floor(m-dq/4,T,dq,D+p/4,Q-a.sq(p)/4,p)
    x1=a.ordinary_floor(m+dq*u,T+a.half/l,dq,D-p*u,Q+a.sq(p)*u,p)
    return a.least(x0,x1)

def high(a,M,l):
    beta,omega=a.iv('.61'),a.iv('.25')
    G,m,T,L=projection(a,M,l,beta,omega,a.iv('.83')*omega)
    dq=omega*L
    p=a.E/(M.a+a.r/3)
    gain=1-omega*beta-(1+a.SIGMA)*a.CAP*dq/(a.CAP+p)
    pos(gain,'high contact gain')
    return G+gain*a.iv('.00565')+ordinary(a,M,l,m,T,dq)

def regular(a,M,l,w):
    beta,omega,dq,tau0=w
    G,m,T,L=projection(a,M,l,beta,omega,omega*tau0)
    boost=1-a.CAP/l-omega*beta
    pos(boost*l-a.THIRD*(1+omega*l),'residual transverse')
    a.inside(dq,0,1,'ordinary multiplier')
    p=a.E/(M.a+a.r/3)
    third=a.third_floor(M,omega,beta,L,dq,p,boost)
    return G+third+ordinary(a,M,l,m,T,dq)

def small(a,M,l):
    iv,sq=a.iv,a.sq
    z0=a.GAP
    z1=iv('.0038')
    chi=1+a.SIGMA
    p=a.E/(M.a+a.r/3)
    b=a.FLOOR_B
    D=a.CAP
    E=p*(a.r/3-b)-3*sq(a.E)
    H=b+M.a-M.Da+iv('.87')*a.E+iv('.752')*D
    pos(H+chi*z0,'small denominator')
    pos(E-(H+chi*z0)*D,'small initial')
    pos((H+chi*z1)*D-E,'small reference')
    T=a.T0+a.half/l
    x=E/(H+chi*z1)
    def normal(y):
        return a.add(a.mul((1-sq(y)).root(),a.w),a.mul(y,a.k))
    m=normal(l-D)
    A=a.dot(M.nS,m)
    R=(a.dot(M.nS,normal(l))-A)/D
    pos(A,'small projection')
    pos(R,'small endpoint comparison')
    K=M.sd+M.Bc
    # Fixed short recursion selects a witness.  Only its final inequality
    # enters the proof.  Leave a small gap to keep the check strict.
    zeta=iv(0)
    for step in range(6):
        kappa=1-chi*sq(x)*(a.M0-zeta-2*T*x)/E
        eta=kappa/K
        rate=1/(eta*l)-1
        budget=eta*R*(1+A/rate)
        if step<5:
            zeta=budget*iv('.9999')
    pos(zeta,'small rotation credit')
    pos(budget-zeta,'small credit budget')
    pos(a.M0-zeta-3*T*D,'small tangent convexity')
    a.inside(kappa,0,1,'small slope')
    f0=a.least(z0+a.M0*D-T*sq(D),
               z1+a.M0*x-T*sq(x)-kappa*(z1-z0)+zeta*(D-x))
    c=M.Da-z0
    G=a.dot(M.nS,a.sub(a.add(a.L(c),m),M.U))+M.sd*(M.b0-b)+M.Bc*(c-M.d0)
    V=a.dot(M.nS,a.rot(m))
    pos(K-kappa*l,'small square')
    return f0+kappa/K*a.lib.pos(G-sq(V)/(2*(K/(kappa*l)-1)))

def point(a,M,i):
    require(type(i) is int and 150<=i<=200,'point range')
    l=a.iv(i)/2000
    values=tuple(map(a.fade,(regular(a,M,l,witness(a,i)),small(a,M,l),high(a,M,l))))
    z=min(*values,800000)
    require(0<z<=800000 and reverse(a,M,l,z),('point entry',i))
    return (z,*values)

def verify(upper=None,detail=False):
    upper=baseline() if upper is None else Path(upper).resolve()
    a=api(upper)
    M=a.model()
    screen(a,M)
    screen_right(upper)
    table={i:point(a,M,i) for i in range(150,201)}
    return table if detail else {i:row[0] for i,row in table.items()}

if __name__=='__main__':
    print(json.dumps(verify(*sys.argv[1:],detail=True)))
