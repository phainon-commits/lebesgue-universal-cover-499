"""Outward singleton checks using an already satisfied long support.
EXTEND=False uses only the old endpoint for the moving small-B subcase.
EXTEND=True also needs the .0134,.00659 endpoint theorem for that subcase.
"""
from pathlib import Path
from fractions import Fraction
import sys
import json
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import extra214 as x
import endpoint214 as ep
from extra214 import pos,require,reverse
RIGHT=Path('uw28/right74/right90')
FIRST=179
LAST=200
COST=950000
K=10**8

def screen_right(upper):
    # joint255 checks every sign and the cone orientation on [.0195,.100].
    # The additional price tests are for [.0895,.100] only.
    x.screen_right(upper)
    import joint255 as j
    iv=j.iv
    l,h,z=iv(FIRST)/2000,iv(LAST)/2000,iv(COST)/K
    a=j.middle()['a']
    Da=j.D(a)
    reach=iv(57)*iv('.000255')
    pos(Da-iv('.1280')-z,'wide terminal')
    pos(Da-a-iv('.0006681')-z,'wide ordinary')
    pos(l-2*z,'wide range')
    F=iv('.527')-iv('.85')*h/(1+(1-j.sq(h)).root())-z-iv('.528')*(2*z/l).root()
    pos(F,'wide static factor')
    pos(l*F-iv('.00016')-iv('.472')*reach,'wide static')
    V=j.sub(j.L(Da),j.N(reach-a))
    m0=j.add(j.mul(-j.half,V),j.mul((1/j.dot(V,V)-iv('.25')).root(),j.rot(V)))
    n0=j.add(V,m0)
    J=j.half+(a+Da+iv('.001'))/(2*j.r)
    H=2*a-Da-reach-iv('.00135')
    W=iv('3.84')
    fee=(W*(J*j.dot(n0,j.j)-H*j.dot(n0,j.v))+iv('.791')*iv('.000255')*j.sq(W))/((1-j.sq(h)).root()*j.det(n0,m0))
    d=l-j.dot(m0,j.k)
    pos(d-iv('.000255')*fee-z,'wide derivative')
    pos(j.sq(d)/2-iv('.000255')*fee*d-z*l,'wide circles')

def cosine(a,l):
    return (1-a.sq(l)).root()

def interpolate(a,M,i,j,price,long):
    """Transfer a price at j/2000 using an actual long support."""
    require(0<j<=i,'order')
    if i==j:
        return price
    n,value=long
    l,h=a.iv(j)/2000,a.iv(i)/2000
    u,v=a.dot(n,a.w),a.dot(n,a.k)
    C,c=cosine(a,l),cosine(a,h)
    d=C*v-l*u
    pos(d,'oriented supports')
    A=(c*v-h*u)/d
    B=(C*h-l*c)/d
    pos(A,'first coefficient')
    pos(B,'second coefficient')
    H=A*(1-C/2+l*(M.Da-price))+B*value
    return (1-c/2+h*M.Da-H)/h

def check_credit(a,M):
    iv,sq,r,D=a.iv,a.sq,a.r,a.CAP
    l=iv(FIRST)/2000
    z0=a.GAP
    def normal(y):
        return a.add(a.mul(cosine(a,y),a.w),a.mul(y,a.k))
    m=normal(l-D)
    A=a.dot(M.nS,m)
    R=(a.dot(M.nS,normal(l))-A)/D
    pos(A,'projection sign')
    pos(R,'projection growth')
    K0=M.sd+M.Bc
    c=M.Da-z0
    b=a.FLOOR_B
    G=a.dot(M.nS,a.sub(a.add(a.L(c),m),M.U))+M.sd*(M.b0-b)+M.Bc*(c-M.d0)
    V=a.dot(M.nS,a.rot(m))
    def certificate(f,kappa,zeta):
        L=kappa/K0
        rate=1/(L*l)-1
        pos(rate,'square budget')
        pos(L*R*(1+A/rate)-zeta,'rotation budget')
        return f+L*(G-sq(V)/(2*rate))
    full=certificate(z0+a.M0*D-(a.T0+a.half/l)*sq(D),iv(1),iv(0))
    p=a.E/(M.a+r/3)
    E=p*(r/3-b)-3*sq(a.E)
    H=b+M.a-M.Da+iv('.87')*a.E
    chi=1+a.SIGMA
    pos(E,'positive numerator')
    pos(H+chi*z0,'positive denominator')
    cmin=M.Da-iv('.00565')
    pos(-a.Dprime(cmin)-1,'contact derivative')
    def mu(z):
        return a.half+(M.Da-z-2*b-iv('1.74')*a.E)/(2*r)
    h=iv('.752')
    T=h/r-(iv('.75')/r+cmin)*(a.half-sq(D)/24)+D/6
    nu=1/l+a.half/r
    pos(T,'quadratic coefficient')
    pos(nu*iv('.999')-1/r,'charged contact')
    pos(nu*h-1/(2*r),'equality branch')
    # Direct upper estimate for delta_v, including the cross term.
    pos(1-p/(2*r)-iv('.999'),'u weight')
    pos(iv('.87')*a.E-p*(a.half-(cmin+M.eta)/(2*r)),'cross loss')
    pos(3*sq(a.E)-sq(p)/2,'normal residual')
    z1=iv('.00412')
    zeta=iv('.08229')
    den=H+chi*z1
    X=2*E/(den+(sq(den)+4*h*E).root())
    pos(X,'reference positive')
    pos(D-X,'reference in interval')
    lo=mu(iv('.00565'))
    pos(lo-zeta-2*T*D-nu*(H+chi*iv('.00565')+2*h*D),'step monotonicity')
    pos(lo-zeta-3*T*D-T*h*sq(D)*D/E,'reference convex')
    kappa=1-X/(2*r)-chi*sq(X)/(E+h*sq(X))*(mu(z1)-zeta-2*T*X)
    a.inside(kappa,0,1,'reference slope')
    f=z1+E/r+mu(z1)*X-T*sq(X)+zeta*(D-X)-kappa*(z1-z0)
    return full,certificate(f,kappa,zeta)

def conditional(upper,*,extended=False,detail=False):
    """Verify the new prices conditional on the parent placement,
    the common EXTRA214 checks, and, only if extended, ENDPOINT215.
    This path deliberately does not rerun the critical-angle subdivision.
    """
    upper=Path(upper).resolve()
    c,entry=ep.get(upper)
    a=x.api(upper)
    M=a.model()
    x.screen(a,M)
    screen_right(upper)
    old=(M.m,a.dot(M.m,M.m).root()+a.dot(M.m,a.L(M.eta)))
    if extended:
        N=ep.build(c,'.00659')
        moving=(N.m,a.dot(N.m,N.U)-N.Y)
    else:
        moving=old
    iv=a.iv
    D=a.CAP
    angle=iv('.082')
    cost=M.Da-iv('.1344')
    T=a.T0+a.half/angle
    pos(a.M0-2*T*D,'monotone ordinary')
    def phi(y):
        return a.M0*y-T*a.sq(y)
    pos(iv('.008')+phi(a.XS)-cost,'large z constrained')
    pos(iv('.0042')+phi(D)-cost,'large x constrained')
    credit=check_credit(a,M)
    psmall=a.least(*credit)
    table={}
    for i in range(FIRST,LAST+1):
        l=iv(i)/2000
        static=interpolate(a,M,i,164,cost,old)
        small=interpolate(a,M,i,FIRST,psmall,moving)
        high=x.high(a,M,l)
        regular=x.regular(a,M,l,x.witness(a,i))
        values=tuple(map(a.fade,(regular,small,high,static)))
        z=min(COST,*values)
        require(0<z<=COST and reverse(a,M,l,z),('wide reverse',i))
        table[i]=(z,*values) if detail else z
    return table

def verify(upper,*,extended=True):
    """Run the additional critical-angle scan once, if applicable."""
    table=conditional(upper,extended=extended)
    report=dict(prices=table)
    if extended:
        import endpoint215
        report['endpoint']=endpoint215.verify(upper)
    return report

if __name__=='__main__':
    upper=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else x.baseline()
    print(json.dumps(verify(upper),sort_keys=True))
