"""Static mirror pairing for e=.000270.  Only fixed interval operations."""
from pathlib import Path
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parents[5]/'poly58'))
import link108 as lib
from link108 import (Tests,iv,I,r,k,w,j,v,dot,D,Dprime,sq,sub,half,roots,rot,
                     mul,add,least,greatest,stop,middle,require,inside,N,L,zero,span,RATE)
E=iv('.000270')
CAP=30*E
FLOOR=iv('2.62')*E
P=iv('35.75')
MAXD=iv('.00042039')
SLOPE=iv('15.58')
RHO0=iv('.0002248')
LOW=iv('.0174')
RLOW=iv('.00053')
UPPER=[('.037','.04','.00120'),('.04','.0425','.00144'),('.0425','.045','.00170'),
       ('.045','.05','.00196'),('.05','.055','.00250'),('.055','.06','.00310'),
       ('.06','.065','.00405'),('.065','.07','.00490'),('.07','.072','.00560'),
       ('.072','.075','.0058'),('.075','.08','.00635')]


def model(price=P):
    M=lib.model(middle())
    M.eta=M.a+FLOOR
    M.scale=price
    M.lam=price*E
    M.m=add(M.n,mul(M.lam,M.t))
    M.cost=(dot(M.m,sub(M.U,L(M.eta)))-dot(M.m,M.m).root())/E
    return M


def locate(M,s,d):
    return sub(sub(M.U,mul(s,M.t)),mul(d,M.n))


def tangent(M,s,d):
    y=locate(M,s,d)
    (b,gb),(c,gc)=roots(y)
    df=add(M.nS,add(mul(M.sd,gb),mul(M.Bc,gc)))
    f=dot(M.nS,sub(y,M.U))+M.sd*(M.b0+b)+M.Bc*(c-M.d0)
    return f,-dot(df,M.t),dot(df,M.n)


def entry(M,arc=iv('.022'),floor=LOW,near=MAXD,lever=iv('.04220'),rho0=RHO0,
          dmin=iv('.126433'),zlo=RLOW):
    C=Tests()
    a,n,t,U,la,eta,Y=M.a,M.n,M.t,M.U,M.lam,M.eta,M.cost*E
    Da,b0=M.Da,M.b0
    # Full arc, both tails, old IT and the endpoint reduction.
    A=L(a)
    I0=(iv(0),A[1]+(1-sq(A[0])).root())
    delta=sub(I0,A)
    zero(dot(n,sub(U,A))-1)
    C('I normal',dot(delta,n))
    vi=sub(I0,N(a))
    m=sub(n,mul(arc,t))
    C('I turn',dot(rot(vi),delta))
    C('I order',dot(rot(vi),m))
    C('I interval',dot(rot(m),delta))
    C('I aperture',-dot(delta,t)-iv('.019')*dot(delta,n))
    C('order t',-dot(t,k))
    C('ell low',dot(n,k)+la*dot(t,k)-iv('.1')*(1+sq(arc)).root())
    C('ell high',half-dot(n,k)+arc*dot(t,k))
    C('pitch',la)
    C('arc length',arc-la)
    C('eta',eta-iv('.125625'))
    C('endpoint derivative',dot(t,sub(U,L(eta)))-la-lever)
    C('positive failure',iv('.04')*la-Y)
    C('lower scale',M.cost-iv('1.32218'))
    C('upper scale',iv('1.32220')-M.cost)
    C('bounded failure',near*(1-SLOPE*la)-Y)
    # This distance is needed only for dual failures, with both
    # contacts no higher than D(eta).
    C('left coordinate',iv('.970')*iv('.00589')+M.d0-D(eta)-iv('14.295')*near)
    C('distance',sq(iv('.00642'))-sq(iv('.00589'))-sq(near))
    C('lower root',-M.U[0]+t[0]*lever)
    C('segment x',-t[0])
    C('segment y',-t[1])
    C('Bproj',iv('.04720')-b0-(iv('1.42')*SLOPE+iv('2.372'))*near)
    # The endpoint controls s<=lever. Use a second tangent farther
    # out only for the exchanged hand where B may exceed beta(lever).
    tail=iv('.0458')
    roof=Y-lever*la+arc*(tail-lever)
    C('second separation',tail-lever)
    C('second distance',sq(iv('.00642'))-sq(tail-iv('.04445'))-sq(iv('.00091')))
    C('second price',rho0-roof)
    b,gb=roots(locate(M,tail,roof))[0]
    C('at lever',b-iv('.04720'))
    C('lever direction',-dot(gb,t)-arc*dot(gb,n))
    C('lever monotonic',dot(gb,n))
    bb,g=roots(locate(M,lever,Y-lever*la))[0]
    C('direct gradient',dot(g,n))
    C('direct cone',-dot(g,t)-arc*dot(g,n))
    C('direct height',bb-iv('.038'))
    C('moving lever',bb-(dot(g,g)).root()*24*E)

    # Tangents to the paired contact coordinates.
    f,g,h=tangent(M,iv(0),iv(0))
    zero(f)
    C('F s+',g)
    C('F d-',h)
    bT,bN=dot(M.gb,t),dot(M.gb,n)
    cT,cN=dot(M.gc,t),dot(M.gc,n)
    C('b lower',bT+iv('1.42'))
    C('b upper',-bT-iv('1.41'))
    C('b n+',bN)
    C('b n upper',iv('2.372')-bN)
    C('c t low',cT-iv('.970'))
    C('c t high',iv('.971')-cT)
    C('c n low',cN-iv('14.294'))
    C('c n high',iv('14.295')-cN)
    C('c difference',SLOPE*cT-cN)
    C('c separation',M.d0-D(eta))
    C('B excl',iv('.04720')-b0)
    x=iv('.01370')
    f,g,h=tangent(M,x,rho0)
    C('support price',rho0-Y+x*la)
    C('F tangent',f)
    C('F slope',g)
    C('F normal',h)
    # A tangent to chi near the upper endpoint replaces the coarse
    # one at U. Both coefficients are checked before substitution.
    cStar,gStar=roots(locate(M,x,rho0))[1]
    dStar=dot(gStar,n)
    sStar=dot(gStar,t)-la*dStar
    C('c angle',sStar)
    C('c normal',dStar)
    C('c min',cStar-iv('.13019'))
    C('cost slope',M.X1-M.X0*la+M.Bc*sStar)
    C('cost normal',M.X0)
    C('B low',(b0-iv('.01670'))*M.sd-M.X1*x-M.X0*rho0-M.Bc*(M.d0-cStar))
    C('full arc d',iv('.1422')-D(eta))
    C('tilt safe C',-M.S['p'][1]*(eta-a)-iv('.00014'))
    C('small B pair',M.Bc*(iv('.131')-M.d0)+M.sd*(M.b0-floor)-M.X1*x-M.X0*rho0)
    C('small B slope',M.X1-M.X0*la)
    cm=iv('.13605')
    C('high arc c',Da-iv('.00635')-cm)
    C('high arc d',iv('.13189')-D(cm))
    C('no double',cm-D(cm))
    C('low arc d',iv('.126')-D(Da-zlo))
    C('high arc C',-M.S['p'][1]*(cm-a)-iv('.00506'))
    C('high arc swap',iv('.00091')-(iv('.13189')-a)*dot(n,k))
    C('double swap',iv('.13772')-D(iv('.13019')))
    C('B high',iv('.11101')-a+53*E)
    C('D2',a-53*E-iv('.109'))
    C('projection',iv('.017')-iv('.472')*53*E)
    C('third point',eta-iv('.115'))
    C('w static',M.d0-iv('.13189'))
    def check(s,B,d):
        x=iv(s)
        (beta,gb),(chi,gc)=roots(locate(M,x,Y-x*la))
        D1=dot(gc,rot(M.m))/dot(gb,rot(M.m))
        C('slope '+s,-D1)
        C('cone '+s,dot(sub(gc,mul(D1,gb)),n))
        C('d '+s,chi+D1*(B-beta)-d)
    check('.0326',floor,dmin)
    check('.032835',iv('.0185'),iv('.126389'))
    check('.0344',b0-iv('.015'),iv('.12626'))
    check('.0389277',iv('.0315'),a+iv('.000673'))
    check('.0393782',iv('.0325'),a+iv('.00063'))
    C('paired eta',eta-M.c0)
    C('handover reserve',iv('.472')*53*E-iv('.00675'))
    C('handover lower',cm-iv('.126433'))
    C('low impossible',iv('.13019')-iv('.126'))
    ch=iv('.14135')
    C('c tiny',ch-D(dmin))
    C('c small',iv('.141515')-D(iv('.12626')))
    C('reverse short',Da-iv('.00106')-ch)
    C('S k',dot(M.nS,k)-iv('.0986'))
    C('S w',dot(M.nS,w)-iv('.995'))
    for l,h,p in UPPER:
        lo,hi,b=iv(l),iv(h),iv(p)
        m=add(mul((1-sq(lo)).root(),w),mul(lo,k))
        cs=Da-b
        err=dot(M.nS,rot(m)).ab()*(2*hi*(ch-cs)).root()
        C('reverse '+l,dot(M.nS,sub(add(L(cs),m),U))-err+M.sd*(b0-floor)+M.Bc*(cs-M.d0))
    return C.stats


def ordinary(M,slow=iv('2.8'),fast=iv('30'),S=iv('.250195'),p=iv('.7905'),
             zlow=RLOW,velocity=iv('.5624')):
    C=Tests()
    a,Da,V=M.a,M.Da,M.b0
    T=a+r/3
    b=a-53*E
    dm=iv('.12626')
    Dmin=iv('.00239')
    Dmax=iv('.1186')
    cf=iv('.13019')
    dc=iv('.13772')
    A2=sq(dc)+sq((2*Da-a)/(2*r))
    C('A bound',sq(iv('.2'))-A2)
    C('D min corner',iv('.0167')+M.eta-iv('.131')-Dmin)
    C('D min 0',LOW+iv('.126389')-D(iv('.126389'))-Dmin)
    C('D min 1',iv('.0185')+dm-D(dm)-Dmin)
    C('D min 2',V-iv('.015')+a-Da-Dmin)
    C('D max',Dmax-b-dc+cf)
    C('eta min',(r/3-b)/T-iv('.4291'))
    C('eps',iv('2.42')-1/T)

    x=fast*E
    C('trig radius',iv('.143')-Da)
    C('trig',S-half*half-iv('.143')*x/6)
    C('recenter',p-2*S-iv('.58')*half)
    C('displacement',24-fast*(iv('.58')+iv('.2')+x*p))
    C('tilt speed',iv('.355')-half+(a+cf)/(2*r))
    C('tilt linear',iv('.87')-iv('2.42')*iv('.355'))
    C('tilt quadratic',3-sq(iv('2.42'))*half)
    C('tilt error',iv('.752')-3*S-iv('2.42')*p*E)
    C('angle lower',iv('.4291')-slow*Dmax-E*(iv('.752')*sq(slow)+iv('.87')*slow+3))
    C.equal('angle upper',iv('705.9'),iv('.752')*sq(fast)+iv('.87')*fast+3)
    g=iv('.13728')
    C('v corner', (iv('.0167')+M.eta-iv('.131'))*(1-sq(x)/6)-iv('.75')*x)
    C('v small', (LOW+M.eta-g)*(1-sq(x)/6)-iv('.75')*x)
    H=sub(L(g),(-half,D(g)))
    C('v D',-Dprime(g)-1)
    C('v cone',dot(H,k)-iv('.48'))
    C('v cone derivative',1-half*Dprime(g))
    C('v cone angle',1-sq(x)/2-x/iv('.48'))
    C('v large',(LOW+2*iv('.126389')-g-D(g))*(1-sq(x)/6)-iv('.25')*x)
    C('v large rest',(iv('.0185')+2*M.eta-g-D(g))*(1-sq(x)/6)-iv('.25')*x)
    C('N reserve',a+iv('.0167')-24*E-iv('.13552'))
    C('lower contact',M.eta-(24+fast)*E-iv('.1114'))
    C('far E',iv('.00675')-24*E-iv('.0000332'))
    C('w inner',half+(2*a-Da)/(2*r)-velocity)
    C('w other',half+(2*cf-dc)/(2*r)-iv('.56'))
    H=sub(L(Da),(-half,a))
    C('low rate',-H[1]-iv('.9499')*dot(H,k))
    C('low error',iv('1.55')*dot(H,k)-p)
    C('low monotone',iv('.9499')*iv('.56')-iv('3.10')*x)
    C('low price',iv('.9499')*(FLOOR+iv('.56')*slow*E)-iv('1.55')*sq(slow*E)-zlow)
    return C.stats


def run():
    M=model()
    rows=entry(M)
    move=ordinary(M)
    errors=[]
    def refuse(tag,checker,**kw):
        try:checker(M,**{k:iv(v)for k,v in kw.items()})
        except ValueError as why:
            require(tag in str(why),('wrong rejection',tag,str(why)))
            errors.append(tag)
        else:raise ValueError(('accepted',tag))
    refuse('I interval',entry,arc='.019')
    refuse('endpoint derivative',entry,lever='.049')
    refuse('bounded failure',entry,near='.00011')
    refuse('support price',entry,rho0='.00008')
    refuse('d .0326',entry,dmin='.1267')
    refuse('c tiny',entry,dmin='.126415')
    refuse('trig',ordinary,S='.25010')
    refuse('recenter',ordinary,p='.7902')
    refuse('angle lower',ordinary,slow='4')
    refuse('low price',ordinary,zlow='.00110')
    refuse('w inner',ordinary,velocity='.564')
    return dict(status='PASS',step=E.rep(),scale=P.rep(),cost=M.cost.rep(),eta=M.eta.rep(),
                count=len(rows)+len(move),entry=rows,move=move,reject=errors)


if __name__=='__main__':
    print(json.dumps(run(),sort_keys=True))
