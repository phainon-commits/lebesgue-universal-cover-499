"""End of the fixed arc for step .000270. Outward arithmetic, no optimization."""
from pathlib import Path
from types import SimpleNamespace as NS
from collections import Counter
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parent))
from entry219b import (Tests,iv,I,r,k,w,j,v,dot,D,Dprime,sq,sub,half,roots,rot,
     mul,add,least,greatest,stop,middle,require,inside,N,L,zero,span,RATE,
     E,CAP,FLOOR,P,model,locate,lib)
from spin104 import mirror,turn
SHIFT=iv('.0022')
SEED=iv('.14')
COS_RATE=iv('.6479')
W0=iv('.000376')
SCALE=iv('.999989')
THIRD=iv('.01960')
ALPHA=iv('3.25')
RHO=iv('.99704')
LEFT=iv('-.00589')
RIGHT=iv('.01370')
TOP=iv('1.557')
QT=TOP
SHARE=iv('.70')
REFERENCE=iv('.46')
GRID=10**7
QGRID=10**6

def point(M,s,q):
    return locate(M,s,E*q)

def hull(*xs):
    return I(min(t.l for t in xs),max(t.h for t in xs))


def face(M,n0):
    c=SEED
    d=D(c)
    H=sub(L(d),(-half,c))
    zero(dot(H,H)-1)
    den=dot(H,k)
    zero(Dprime(c)*den-H[1])
    sn=n0[1]
    mu=sn/den
    alpha=n0[0]+mu*dot(H,w)
    Bc=-mu*H[1]
    return NS(n0=n0,nS=mirror(n0),sn=sn,c=c,d=d,H=H,mu=mu,alpha=alpha,Bc=Bc)


def tangent(M,A,s,q=REFERENCE):
    # Psi = f + epsilon (r/3+b_R).
    # The two roots are evaluated on the original, unrotated body.
    y=point(M,s,q)
    (beta,gb),(chi,gc)=roots(y)
    co,sn=A.n0
    d=A.d+Dprime(A.c)*(chi-A.c)
    f=dot(A.nS,y)+sn*(beta-d)-half
    br=d*co-sn/2+(co/2-dot(A.nS,y)+sn*beta)/(2*r)
    eps=E/(M.a+r/3)
    target=f+eps*(r/3+br)
    df=add(A.nS,add(mul(sn,gb),mul(A.Bc,gc)))
    dr=add(mul(co*Dprime(A.c),gc),mul(1/(2*r),sub(mul(sn,gb),A.nS)))
    grad=add(df,mul(eps,dr))
    return target,-dot(grad,M.t),dot(grad,M.n)


def screen(M,top=TOP,burden=iv('.12')):
    C=Tests()
    a,Da,p,la,n,t=M.a,M.Da,M.scale,M.lam,M.n,M.t
    au=M.m[0]+M.m[1]/(2*r)
    aw=M.m[1]/r
    C('A_m',au)
    C('B_m',aw)
    C('h0',M.h0-iv('.009'))
    C('h d',M.an)
    C('h z',M.bn)
    C('error scale',1-sq(CAP)/6-SCALE)
    C('cos ratio',half-sq(CAP)/24-iv('.49999'))
    C('epsilon loss',1-E/(a+r/3)/(2*r)-iv('.999'))
    C('cos speed',SCALE*(half+(iv('.13019')+M.eta)/(2*r))-COS_RATE)
    C('t u',-t[0]-t[1]/(2*r))
    C('t w',-t[1])
    C('tU',iv('.17')-dot(t,M.U).ab())
    C('rough',53-M.cost-24-p*iv('.75'))
    C('h_t',dot(n,M.U)-53*E+(t[0]+t[1]/(2*r))*iv('.13772')-t[1]*iv('.13019')/r-iv('.4'))
    C('motion',dot(n,M.U)-53*E-la*iv('.75')-(au+aw)/2+burden)
    C('regular',SCALE*la*iv('.4')-CAP*burden/2)
    C('positive Q',1-iv('15.58')*(la+CAP))
    C('ceiling',top*(1-iv('15.58')*la)-M.cost)
    C('independent',RIGHT-iv('15.58')*E*top)
    C('static lower',dot(M.U,v)+half-RIGHT-top*E)
    C('static upper',iv('.95')-dot(M.U,v)-half-RIGHT-top*E)
    C('regular cone',(1-sq(iv('.95'))).root()-iv('.28'))
    C('regular positive',1-half*sq(CAP)-CAP*E/(a+r/3)-iv('.0088')/iv('.28'))
    C('regular coefficient',iv('.0088')-CAP-E/(a+r/3))
    C('third dot k',1-sq(dot(M.U,w)+half+(-LEFT)*dot(t,w))-sq(iv('.054')))
    C('third dot w',dot(M.U,w)+half-RIGHT-top*E)
    C('third axis',dot(t,w))
    C('third normal',dot(n,w))
    C('third root',iv('.968')*E-iv('.00067')*(iv('.107')+iv('.75015')*iv('.00067')))
    C('third offset',iv('.00067')*iv('.413')-E)
    C('third sign',1-E/(a+r/3))
    C('ordinary pair',M.d0-D(M.eta)+iv('14.295')*(-E*top)-iv('.970')*LEFT)
    return C.stats


def shifted(M,shift=SHIFT,allowance=iv('.00135')):
    C=Tests()
    No=mirror(M.nS)
    zero(dot(No,No)-1)
    C('shift positive',shift)
    Nr=turn(((1-sq(shift))/(1+sq(shift)),2*shift/(1+sq(shift))),No)
    zero(dot(Nr,Nr)-1)
    C('shift upper',iv('.005')-2*shift)
    C('new quadrant',Nr[0])
    C('increase sine',Nr[1]-No[1])
    C('decrease cosine',No[0]-Nr[0])
    for tag,Dn in (('base',No),('end',Nr)):
        Z=face(M,Dn)
        y=point(M,iv(0),QT)
        (beta,gb),(chi,gc)=roots(y)
        f=dot(Z.nS,y)+Z.sn*(beta-Z.d-Dprime(Z.c)*(chi-Z.c))-half
        df=add(Z.nS,add(mul(Z.sn,gb),mul(Z.Bc,gc)))
        G=-dot(df,M.t)
        C('normal '+tag,dot(df,M.n))
        C('budget '+tag,f+least(G*LEFT,G*RIGHT)+allowance)
    C('positive harmonic',half-allowance)
    co=hull(No[0],Nr[0])
    si=hull(No[1],Nr[1])
    A=face(M,(co,si))
    C('positive H',dot(A.H,k))
    C('vertical H',-A.H[1]-iv('.48'))
    C('alpha',A.alpha-iv('.79'))
    C('mu',A.mu)
    C('decomposition',1-sq(CAP)*half-CAP/iv('.48'))
    C('sine',si-iv('.098'))
    C('cosine',co-iv('.99'))
    for sl,sh,suffix in ((LEFT,iv('.0035'),'L'),(iv('.0035'),RIGHT,'R')):
        ys=[point(M,s,q) for s in (sl,sh) for q in (iv(0),QT)]
        xs=[mirror(y) for y in ys]
        X=hull(*(p[0] for p in xs))
        Y=hull(*(p[1] for p in xs))
        Bs=[-roots(y)[0][0] for y in ys]
        Cs=[roots(y)[1][0] for y in ys]
        (rb,gb),_=roots(point(M,sl,QT))
        _,(rc,gc)=roots(point(M,sh,QT))
        C('B tangent s '+suffix,-dot(gb,M.t))
        C('B tangent q '+suffix,dot(gb,M.n))
        C('c tangent s '+suffix,dot(gc,M.t))
        C('c tangent q '+suffix,dot(gc,M.n))
        B=hull(-rb,*Bs)
        chi=hull(rc,*Cs)
        d=A.d+Dprime(A.c)*(chi-A.c)
        tu=half-co*X-si*Y
        tv=-half+co*half-si*B
        # Reference points Sy, N(-beta(y)), L(d) for the three rotated supports.
        DR=-si*X+co*Y+(tv-tu/2)/r
        CR=B*co+si*half+(tv-2*tu)/(2*r)
        BR=d*co-si*half+(tu+tv)/(2*r)
        dl=DR-(2*allowance).root()
        ch=CR+allowance/r
        bl=BR-(co/si+half/r)*allowance
        bh=BR+(1/(si*A.alpha)+half/r)*allowance
        C('d positive '+suffix,dl)
        C('transport '+suffix,-M.S['p'][1]*(DR-M.a)-M.S['p'][0]*allowance)
        C('c upper '+suffix,M.a-ch)
        C('b positive '+suffix,bl)
        C('b upper '+suffix,M.a-53*E-bh)
        # Use the transformed M(c) itself, avoiding a loss in tangential projection.
        XX=co*half-si*span('.13019','.1425')-tu
        YY=si*half+co*span('.13019','.1425')+(tv-tu/2)/r
        C('q image '+suffix,dot(M.S['q'],(XX,YY))-half-iv('.0000332'))
    C('root tilt',E*r/(3*(M.a+r/3))-sq(E/(M.a+r/3))/2)
    C('q first',M.S['q'][0])
    C('q second',M.S['q'][1])
    C('c bound',iv('.1425')-M.Da)
    C('v bound',r*iv('.58')-half-allowance)
    return face(M,Nr),C.stats


def changed(M,A,reserve=W0,share=SHARE):
    Eps=E/(M.a+r/3)
    c,s=A.n0
    H=A.H
    terms=Tests()
    alpha=c+Eps*s+(s-Eps*c)*dot(H,w)/dot(H,k)
    weight=-(s-Eps*c)*Dprime(A.c)
    terms.equal('flat threshold',A.c,SEED)
    terms('tilt correction',1-Eps/(2*r))
    terms('tilt transverse',s-Eps*c)
    terms('tilt first',alpha)
    terms('tilt weight',weight)
    terms('tilt share',1-share-iv('3.2')*CAP*M.m[1]/(r*weight))
    H1=sub(N(M.a),(half,M.Da))
    terms('third reserve',reserve-E*(ALPHA*dot(H1,j)+RHO*dot(H1,v))/(-H1[1]))
    terms('third coefficient',iv('2.26')-half/r-H1[0]/H1[1])
    terms('third slope',iv('.55')-half-(M.Da-2*iv('.0299'))/(2*r))
    terms.equal('third limit',THIRD,iv('.01960'))
    terms('third signs',iv('.999')-THIRD/(2*r))
    terms('third cosine',1-sq(THIRD)-sq(iv('.999')))
    terms('third c',iv('.5')-(M.Da+iv('.25')/r))
    terms('third K',half-iv('.0472')/r-iv('.5')*THIRD/iv('.999'))
    terms('third extra',(M.Da-iv('.00635')+iv('.0299'))/r-iv('.18'))
    terms('third derivative',M.a-ALPHA*E-2*iv('1.06')*iv('.55')*THIRD+iv('.68')*THIRD+iv('.0299')-M.Da)
    terms('third gain',1-iv('2.26')*THIRD)
    terms('third mixed',M.Da-iv('.00635')-iv('.0472'))
    terms('rate derivative',-Dprime(SEED))
    terms.equal('regular angle',COS_RATE,iv('.6479'))
    return terms.stats


def third(M,b,z):
    # An upper bound for the allowed sine while W>0.
    c=M.Da-z
    K=half+(c-2*b)/(2*r)
    top=THIRD
    for i in range(5):
        R=1-(1-sq(top)).root()
        nxt=(z+W0+(c+iv('.25')/r)*R)/K
        if nxt.h>=top.l:
            break
        top=nxt
    top=least(THIRD,top+iv('1e-8'))
    C=(1-sq(top)).root()
    R=1-C
    width=z-K*top+(c+iv('.25')/r)*R+W0
    terminal=RHO*E*C-R/2-top*(M.a-ALPHA*E)-top*(b-c)*C-top*((b+c)*top+R)/(2*r)
    return width.h<0 and terminal.l>0


def price(M,lo,hi,Q,out):
    # A tighter lower bound than link108.row for the ordinary motion.
    b,z1,z2=out.B,out.zmin,out.zmax
    au=M.m[0]+M.m[1]/(2*r)
    aw=M.m[1]/r
    slope=Dprime(SEED)
    def tangent(z):
        return D(SEED)+slope*(M.Da-z-SEED)
    dmax=tangent(z2)
    cmin=M.Da-z2
    ht=dot(M.n,M.U)-E*Q+(M.t[0]+M.t[1]/(2*r))*dmax-M.t[1]*cmin/r
    inside(ht,'.40',1,'ht')
    theta=iv('.49999')*(dot(M.n,M.U)-E*Q+E*M.scale*(dot(M.t,M.U)-hi)+(au+aw)/2)
    inside(theta-au/2,0,1,'curvature')
    base=M.h0+lo+E*M.scale*ht
    cost=E*aw*out.H*out.remaining/out.chargeC
    inside(SCALE*(base+M.bn*z1+M.an*FLOOR)-cost,0,1,'adjusted positive')
    eta=(r/3-b)/(r/3+M.a)
    eps=E/(r/3+M.a)
    start=b+dmax-cmin-eps*COS_RATE
    inside(start,0,'.1','start')
    xmin=least(CAP,2*eta*E/(start+(sq(start)+eta*E).root()))
    xmin=least(xmin,eta*E/(b+dmax-cmin))
    inside(xmin,0,'.00811','root')
    pay=30*(SCALE*(base+M.bn*z1+M.an*FLOOR)-cost+CAP*(theta-au/2))
    for z in (z1,z2):
        d1=tangent(z)-M.a
        inside(d1,0,'.02','height')
        for dd in (FLOOR,d1):
            n0=SCALE*(base+M.bn*z+M.an*dd)-cost
            den=b-M.Da+M.a+z+dd
            inside(den,0,'.10','den')
            pay=least(pay,eta*(n0+xmin*(theta-au/2))/den)
            for x in (xmin,CAP):
                D1=den+x/4-eps*COS_RATE
                inside(D1,0,'.10','motion denominator')
                pay=least(pay,eta*(n0+x*theta)/D1)
    return pay,xmin


def row(M,A,lo,hi,low,Q):
    F,G,H=tangent(M,A,lo)
    inside(H,0,'3.2','tangent normal')
    q0=REFERENCE+(F+least(iv(0),G*(hi-lo)))/(E*H)
    if q0.l>Q.h:return 'tilt'
    (beta,gb),_=roots(point(M,lo,Q))
    _,(chi,gc)=roots(point(M,hi,Q))
    inside(-dot(gb,M.t),0,100,'B tangent s')
    inside(dot(gb,M.n),0,100,'B tangent q')
    inside(dot(gc,M.t),0,100,'c tangent s')
    inside(dot(gc,M.n),0,100,'c tangent q')
    b=-beta
    z2=M.Da-chi
    inside(b,'.0167','.0472','B')
    if z2.h<(M.Da-D(M.eta)).l:return 'height'
    inside(z2,0,'.015','height')
    err=E*H*lib.pos(Q-q0)
    tilt=E/(M.a+r/3)
    chargeB=(1+tilt/(2*r))*A.sn
    chargeC=-(A.sn-tilt*A.n0[0])*Dprime(SEED)
    # Minima at corners for the two concave functions.
    dy=[roots(point(M,s,q))for s in (lo,hi)for q in (low,Q)]
    Bmin=hull(*[-u[0]for u,_ in dy])-err/chargeB
    zmin=hull(*[M.Da-u[0]for _,u in dy])-err/chargeC
    z1=greatest(M.Da-D(M.eta),zmin)
    if z1.l>z2.h:return 'height'
    zplus=hull(*[M.Da-u[0]-bb[0] for bb,u in dy])-err/least(chargeB,chargeC)
    eligible=(Bmin.l>=iv('.0306').h or (Bmin.l>=iv('.0299').h and (z1.l>=iv('.00460').h or zplus.l>=iv('.03520').h)))
    if eligible and z2.h<=iv('.00635').l and third(M,b,z2):return 'third'
    out=NS(H=H,chargeC=chargeC,remaining=lib.pos(low-q0),q0=q0,B=b,A=Bmin,zmin=I(z1.l,z1.l),zmax=z2)
    out.pay,out.xmin=price(M,lo,hi,Q,out)
    out.margin=greatest(q0,low)+M.scale*lo+out.pay-M.cost
    return out


def scan(M,A,range_s=137000,range_q=1557000):
    require(range_s==137000 and range_q==1557000,'cover')
    pieces=((0,360000),(360000,470000),(470000,510000),(510000,range_q))
    pending=[(i,min(i+4000,range_s),a,b,0) for i in reversed(range(-58900,range_s,4000)) for a,b in pieces]
    total=Counter()
    worst={}
    while pending:
        i,h,j,l,depth=pending.pop()
        if total['tried']%64==0:
            stop()
        require(total['tried']<820,('short proof cell cap',i,h,j,l,dict(total)))
        total['tried']+=1
        lo,hi,low,Q=iv(i)/GRID,iv(h)/GRID,iv(j)/QGRID,iv(l)/QGRID
        out=row(M,A,lo,hi,low,Q)
        if isinstance(out,str):
            total[out]+=1
            continue
        rule='paid' if out.margin.l>0 else None
        if rule:
            total[rule]+=1
            if rule=='paid' and (rule not in worst or out.margin.l<worst[rule][0]):
                worst[rule]=(out.margin.l,[i,h,j,l],lib.record(out))
            continue
        require(depth<50 and (h-i>1 or l-j>1),('resolution',i,h,j,l,lib.record(out)))
        if h-i>1 and (l-j==1 or (h-i)*10>=l-j):
            m=(i+h)//2
            pending.extend(((i,m,j,l,depth+1),(m,h,j,l,depth+1)))
        else:
            m=(j+l)//2
            pending.extend(((i,h,j,m,depth+1),(i,h,m,l,depth+1)))
        total['split']+=1
    require(total['tried']==196+2*total['split'],'tree')
    require(min(total['paid'],total['third'],total['tilt'])>0,'branches')
    return dict(ticks=[-58900,range_s,range_q],counts=dict(total),
        worst={k:dict(cell=v[1],bounds=v[2]) for k,v in worst.items()})


def negative(M,A):
    reject=[]
    def deny(label,fn):
        try:
            fn()
        except ValueError as exc:
            require(label in str(exc),('wrong rejection',label,str(exc)))
            reject.append(label)
        else:
            raise ValueError(('accepted',label))
    deny('ceiling',lambda:screen(M,top=iv('.99')))
    deny('motion',lambda:screen(M,burden=iv('.01')))
    deny('budget',lambda:shifted(M,allowance=iv('.00030')))
    deny('third reserve',lambda:changed(M,A,reserve=iv('.00016')))
    deny('tilt share',lambda:changed(M,A,share=iv('.95')))
    deny('shift positive',lambda:shifted(M,shift=iv(0)))
    deny('shift upper',lambda:shifted(M,shift=iv('.0026')))
    deny('cover',lambda:scan(M,A,range_q=999999))
    deny('cover',lambda:scan(M,A,range_s=87999))
    return reject


def run():
    M=model()
    first=screen(M)
    A,second=shifted(M)
    next_pose=changed(M,A)
    errors=negative(M,A)
    parts=scan(M,A)
    return dict(status='PASS',step=E.rep(),eta=M.eta.rep(),shift=SHIFT.rep(),
        scale=M.scale.rep(),cost=M.cost.rep(),screen=first,critical=second,pivot=next_pose,
        scan=parts,reject=errors)


if __name__=='__main__':
    print(json.dumps(run(),sort_keys=True))
