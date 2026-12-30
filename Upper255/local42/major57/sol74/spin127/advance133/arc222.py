"""ARC222. Fixed interval certificate for .0195 <= ell <= .080.
No optimizer, adaptive search or polygon input.
"""
from pathlib import Path
from fractions import Fraction
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parent))
from entry219b import (Tests,iv,I,r,k,w,j,v,dot,D,Dprime,sq,sub,half,roots,rot,
     mul,add,least,greatest,stop,middle,require,inside,N,L,zero,span,
     E,CAP,FLOOR,P,model,UPPER,lib)
# Node times 1e4, beta, omega, d_q times 1e7. Used only to select a witness.
ANCHORS=[
    [195,5409062,291116,51152],
    [200,5416586,295161,51803],
    [250,5491766,340165,58922],
    [300,5566703,395220,67415],
    [350,5641118,463359,77722],
    [400,5714623,548427,90367],
    [450,5786688,655196,105983],
    [500,5856621,789274,125284],
    [550,5923572,956606,148998],
    [600,5986602,1162367,177703],
    [650,6044819,1409332,211618],
    [700,6097573,1696309,250407],
    [750,6144615,2017647,293143],
    [800,6186123,2364335,338489],
]
RIGHT=['.00065','.00076','.00100','.00125','.00150','.00180','.00210',
       '.00240','.00270','.00300','.00330','.00360']
W=iv('.000376')
DELTA=iv('.99704')*E
ALPHA=iv('3.25')
SIGMA=iv('1.054')
THIRD=iv('.0127')
M0=iv('.563')
T0=iv('.370')
XS=iv('.00090')
BASE=iv('.00635')
FLOOR_B=iv('.0306')
CS=iv('.337')
B=half/r
PITCH=iv('.216')
MULT=iv('1.06')
GAP=iv('.00067')
KAPPA=iv('.647')
DEN=10**8
L0=iv('.0195')
END=iv('.080')


def screen(M,W=W,gap=GAP,kap=KAPPA,m0=M0,t0=T0,cs=CS,xs=XS):
    C=Tests()
    a,Da=M.a,M.Da
    p=E/(a+r/3)
    hi=iv('.00591')
    C.equal('angle',CAP,iv('.00810'))
    C('common cap',CAP-BASE)
    C('K low',half+(2*M.eta-D(M.eta))/(2*r)-m0)
    C('K high',1-half-(2*iv('.13772')-iv('.13019'))/(2*r))
    C('K remainder',t0-(iv('.75')/r-iv('.13019'))/2-CAP/6)
    C('K projection',m0-2*(t0+half/L0)*CAP)
    C('X lower',E*iv('.4291')-iv('.1186')*xs-iv('.752')*sq(xs)-E*iv('.87')*xs-3*sq(E))
    C('Z end',hi+m0*xs-(t0+half/L0)*sq(xs)-BASE)
    C('D derivative',SIGMA+Dprime(Da))
    C('D coefficient',-Dprime(Da-hi)-1)
    Hmin=sub(L(Da-hi),(-half,D(Da-hi)))
    C('H k',dot(Hmin,k)-iv('.48'))
    C('H k monotone',1-half*Dprime(Da-hi))
    C('H positive',1-sq(CAP)/2-CAP/iv('.48'))
    # Small B and the excluded cap.
    C('small D',Da-D(M.eta)-gap)
    q=p*(r/3-FLOOR_B)-3*sq(E)
    den=FLOOR_B+a-Da+(1+SIGMA)*gap+iv('.87')*E+iv('.752')*CAP
    C('small slope',den)
    C('small cap',den*CAP-q)
    x0=q/den
    Tmin=t0+half/END
    C('small derivative',m0-3*Tmin*x0)
    C('small kappa',1-(m0-2*Tmin*x0)*(1+SIGMA)*sq(x0)/q-kap)
    C('small projection',dot(M.nS,k)-END)
    C('small cosine',dot(M.nS,w))
    C('small lambda',L0-CAP)
    C('small square',M.sd+M.Bc-kap*END)
    C('small movement cap',iv('.021')-p*(r/3-FLOOR_B)/CAP)
    C('small B max',iv('.039')-Da+a-iv('.021'))
    C('cap cost',iv('.00351')+m0*CAP-(t0+half/L0)*sq(CAP)-BASE)
    s=iv('.0082')
    C('cap S',iv('.968')*E-iv('.021')*s-iv('.75015')*sq(s))
    cmin=Da-iv('.00351')
    C('cap W',(half+(cmin-iv('.078'))/(2*r))*s-iv('.00351')-W-iv('1.347')*sq(s))
    C('cap monotone',half-2*iv('1.347')*THIRD)
    # After Z end, only z < hi survives. Therefore S < THIRD even if
    # CARRY220 initially allows .01960.
    C('prior large',(iv('.051')+a-Da)*THIRD-iv('.75015')*sq(THIRD)-E)
    C('prior final',(iv('.051')+a-Da)*iv('.01960')-iv('.75015')*sq(iv('.01960'))-E)
    C('prior K',half+(Da-hi-2*iv('.051'))/(2*r)-iv('.519'))
    C('prior decrease',iv('.519')-2*iv('1.347')*iv('.01960'))
    C('prior cut',iv('.519')*THIRD-hi-W-iv('1.347')*sq(THIRD))
    # Short residual interval, z>R is already excluded by ordinary progress.
    C('prior low K',half+(Da-iv('.00106')-2*iv('.11101'))/(2*r)-iv('.45'))
    C('prior low decrease',iv('.45')-2*iv('1.347')*iv('.01960'))
    C('prior low cut',iv('.45')*iv('.004')-iv('.00106')-W-iv('1.347')*sq(iv('.004')))
    # The actual third pose.
    H=sub(N(a),(half,Da))
    hy=-H[1]
    C('third K',PITCH-(Da+iv('.25')/r)*iv('.5001'))
    C('third W',W-(ALPHA*E*dot(H,j)+DELTA*dot(H,v))/hy)
    C('third Y',hy)
    C('third X',-H[0])
    C('third V',-dot(H,v))
    C('third b',dot(H,j))
    C('third ratio',MULT*dot(H,j)-hy)
    C('third tilt',iv('2.26')-H[0]/H[1]-B)
    C('third cap W0',iv('1.347')-PITCH-iv('2.26')*iv('.5001'))
    m1=-dot(M.S['q'],j)/dot(H,j)
    m2=dot(M.S['q'],v)+m1*dot(H,v)
    C('third q j',m1)
    C('third q v',m2)
    C('third q excess',m1*hy*W-m2*E-iv('.0000332'))
    C('third angle floor',iv('.968')*E-iv('.00067')*(iv('.107')+iv('.75015')*iv('.00067')))
    C('third cost nu',iv('.00067')*iv('.413')-E)
    C('third c bound',cs-iv('.5001')*(half+DELTA+(Da-FLOOR_B+B)*THIRD)-B*Da)
    C('third $V$',iv('.1170')-iv('.11101')-hi)
    C('third negative slope',half-iv('.1170')/r-B*W-2*PITCH*THIRD)
    C('third interpolation',1-B*THIRD)
    C('third curvature',iv('.59')-half-B*Da)
    C('ordinary tilt',1-sq(CAP)/2-CAP*p-4*(CAP+p))
    C('ordinary first',1-B*p)
    C('ordinary second',1+B*p)
    C('ordinary B',a+r/3)
    return C.stats


def small(M,l,h):
    m=add(mul((1-sq(l-CAP)).root(),w),mul(l-CAP,k))
    c=M.Da-GAP
    G=dot(M.nS,sub(add(L(c),m),M.U))+M.sd*(M.b0-FLOOR_B)+M.Bc*(c-M.d0)
    K=M.sd+M.Bc
    T=dot(M.nS,rot(m)).ab()
    q=E/(M.a+r/3)*(r/3-FLOOR_B)-3*sq(E)
    den=FLOOR_B+M.a-M.Da+(1+SIGMA)*GAP+iv('.87')*E+iv('.752')*CAP
    x0=q/den
    F0=GAP+M0*x0-(T0+half/l)*sq(x0)
    return F0+KAPPA/K*lib.pos(G-sq(T)/(2*(K/(KAPPA*h)-1)))


def choose(i,anchors=ANCHORS):
    # i/2000 <= ell <= (i+1)/2000. Use the midpoint.
    for L0,H0 in zip(anchors,anchors[1:]):
        a,b=L0[0],H0[0]
        d=10*i+5-2*a
        e=2*(b-a)
        if e>0 and 0<=d<=e:
            return tuple(iv(Fraction((e-d)*x+d*y,e*10**7))
                         for x,y in zip(L0[1:],H0[1:],strict=True))
    raise ValueError(('anchor',i))


def third_floor(M,omega,beta,L,dq,p,boost):
    # Let b=1/(2r). Cubic supporting bound after clearing both denominators.
    Da,a=M.Da,M.a
    D=Da-a+ALPHA*E
    K=half+B*Da
    v=omega*L-dq
    gain=1-omega*beta-(1+SIGMA)*CAP*dq/(CAP+p)-v
    inside(v,0,1,'third lambda')
    inside(gain-MULT*v,0,1,'third payment')
    inside(boost-v-iv('2.26')*THIRD*gain/(1-B*THIRD),0,2,'third budget')
    t=B*v+gain/r
    t1=v*D-t*DELTA-gain*W
    t2=gain*(K-B*W)-v*CS-t*D
    t3=gain*(B*K-PITCH-B*PITCH*THIRD)+t*CS
    inside(t2,0,1,'third quadratic')
    inside(t3,0,1,'third cubic')
    S0=(v*DELTA/t2).root()
    S0=(v*DELTA/(t2+2*t3*S0)).root()
    price=t1-t3*sq(S0)+2*(v*DELTA*(t2+2*t3*S0)).root()
    inside(price,0,1,'third positive')
    return price


def ordinary_floor(Mm,T,dq,K,Q,p):
    # Lower tangent with explicit remainder, independent of the quality of x0.
    x0=iv(0)
    for i in range(4):
        x0=least(CAP,(dq*Q/(Mm-2*T*x0)).root()-p)
    inside(x0,0,'.0082','ordinary proposal')
    rate=Mm-2*T*x0-dq*Q/sq(x0+p)
    curve=dq*Q/((CAP+p)*sq(x0+p))-T
    inside(curve/1000,0,100,'ordinary tangent')
    return dq*(K+Q/(x0+p))+Mm*x0-T*sq(x0)-sq(rate)/(4*curve)


def cell(M,l,h,beta,omega,dq):
    inside(beta,0,1,'second direction')
    inside(omega,0,'.25','second scale')
    inside(dq,0,1,'ordinary multiplier')
    alpha=(1-sq(beta)).root()
    L=r*alpha-half*beta
    inside(L,'.25',1,'second j')
    inside(half*alpha+r*beta,0,2,'second v')
    tau=iv('.83')*omega
    def f(y):return alpha*(1-sq(y)).root()+beta*y
    def g(y):return beta*(1-sq(y)).root()-alpha*y
    inside(g(h),0,1,'increasing')
    den=1-tau*h
    inside(den,0,1,'rational denominator')
    inside(alpha*den-2*tau*(beta+tau/den),0,1,'concavity')
    boost=1-CAP/l-omega*beta
    inside(boost*l-(iv('.004') if l.h<iv('.024').l else THIRD)*(1+omega*h),0,1,'residual transverse')
    inside(1-omega*h,0,1,'residual length')
    K0=omega*(-1-alpha/4+beta*(r/2+M.Da))
    def variable(y):return K0+(omega*f(y)-half*(sq(omega)+sq(tau))*y)/(1-tau*y)
    Mm=M0-omega*g(l)/den
    T=T0+omega*f(h)/(2*den)
    p=E/(M.a+r/3)
    D=M.Da-M.a
    Q=p*(r/3-D)
    W1=third_floor(M,omega,beta,L,dq,p,boost)
    X0=ordinary_floor(Mm-dq/4,T,dq,D+p/4,Q-sq(p)/4,p)
    u=half/SIGMA
    X1=ordinary_floor(Mm+dq*u,T+half/l,dq,D-p*u,Q+sq(p)*u,p)
    common=least(X0,X1)+W1
    return common+variable(l),common+variable(h)


def cap(i):
    lo=i*5
    top=iv('.00106')
    for x,y,z in UPPER:
        if Fraction(x)<=Fraction(lo,10000):top=iv(z)
    j=0 if i<40 else min(11,(i-40)//2+1)
    return least(top,iv(RIGHT[j])) if i<70 else least(top,BASE)


def fade(t):
    return (t.l*DEN)//iv(1).l

def scan(M,lo=39,hi=160):
    require((lo,hi)==(39,160),'closed cover')
    rows=[]
    for i in range(lo,hi):
        if i%32==0:stop()
        l,h=iv(i)/2000,iv(i+1)/2000
        w1,w2,w3=choose(i)
        f,g=cell(M,l,h,w1,w2,w3)
        small_price=small(M,l,h)
        limit=cap(i)
        f0,g0,s0,l0=map(fade,(f,g,small_price,limit))
        a,b=min(f0,s0,l0),min(g0,s0,l0)
        require(0<min(a,b)<=max(a,b)<=635000,'admissible')
        rows.append([i,a,b,l0,s0,f0,g0])
    return rows


def reject(M):
    out=[]
    def deny(name,fn):
        try:fn()
        except ValueError as reason:
            require(name in str(reason),('wrong rejection',name,str(reason)))
            out.append(name)
        else:raise ValueError(('accepted',name))
    deny('K low',lambda:screen(M,m0=iv('.5638')))
    deny('K remainder',lambda:screen(M,t0=iv('.367')))
    deny('X lower',lambda:screen(M,xs=iv('.001')))
    deny('small D',lambda:screen(M,gap=iv('.00068')))
    deny('small kappa',lambda:screen(M,kap=iv('.81')))
    deny('third W',lambda:screen(M,W=iv('.00016752')))
    deny('third c bound',lambda:screen(M,cs=iv('.336')))
    l=iv(150)/2000
    h=iv(151)/2000
    a,b,d=choose(150)
    deny('second j',lambda:cell(M,l,h,iv('.77'),b,d))
    deny('third lambda',lambda:cell(M,l,h,a,b,iv('.1')))
    deny('closed cover',lambda:scan(M,lo=40))
    deny('closed cover',lambda:scan(M,hi=159))
    return out


def verify():
    M=model()
    checks=screen(M)
    refused=reject(M)
    rows=scan(M)
    return dict(status='PASS',step=E.rep(),denominator=DEN,fixed=checks,reject=refused,
                anchors=ANCHORS,prices=rows,scan=dict(count=len(rows),check=len(checks)))


if __name__=='__main__':
    print(json.dumps(verify(),sort_keys=True))
