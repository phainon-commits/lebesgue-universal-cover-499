"""Additional support at lambda=.0134. Inputs are the sealed Upper255 modules.
The critical-angle rectangle is checked entirely by outward integer intervals.
"""
from __future__ import annotations
from collections import Counter
from hashlib import sha256
from pathlib import Path
from types import SimpleNamespace as NS
import sys,json

MANIFEST='6fb2a70bf34d5aa3014a96ba43d831cda497570fabd9ba36cf3b2753e9f5f29f'
ARC=Path('local42/major57/sol74/spin127/advance133')
SMIN=-59100
SMAX=67000
QMAX=1710000

def need(ok,name):
    if not ok:
        raise ValueError(name)

def get(upper):
    upper=Path(upper).resolve()
    manifest=(upper/'MANIFEST.sha256').read_bytes()
    need(sha256(manifest).hexdigest()==MANIFEST,'parent manifest')
    files={str(upper/name):digest for digest,name in
           (line.split('  ',1) for line in manifest.decode('utf8').splitlines())
           if name.endswith('.py')}
    for f,digest in files.items():
        need(sha256(Path(f).read_bytes()).hexdigest()==digest,('parent code',f))
    sys.path.insert(0,str(upper/ARC))
    import ceiling217b as c
    import entry215 as e
    for name,module in (('ceiling217b',c),('entry215',e)):
        need(Path(module.__file__).resolve()==upper/ARC/(name+'.py'),'parent module')
    return c,e

def build(c,pivot='.006',angle='.0134'):
    iv=c.iv
    old=c.model()
    M=c.model(iv(angle)/c.E)
    need((M.lam-old.lam).l>0,'increasing angle')
    M.pivot=iv(pivot)
    M.true_cost=M.cost
    M.cost=old.cost+(M.lam-old.lam)*M.pivot/c.E
    M.Y=M.cost*c.E
    return M

def screen(c,e,M):
    iv,dot,sub,sq,r,E,cD=c.iv,c.dot,c.sub,c.sq,c.r,c.E,c.CAP
    C=c.Tests()
    a,Da,p,la,n,t=M.a,M.Da,M.scale,M.lam,M.n,M.t
    au=M.m[0]+M.m[1]/(2*r)
    aw=M.m[1]/r
    norm=dot(M.m,M.m).root()
    ell=dot(M.m,c.k)/norm
    C('circle excess',(M.true_cost-M.cost)*E-iv('.00015'))
    C('axial orientation',dot(M.m,c.w))
    C('axial lower',ell-iv('.1239'))
    C('axial upper',iv('.124')-ell)
    C('right combination',iv('.527')*(1-sq(ell)).root()-iv('.85')*ell)
    C('long transfer',iv('.527')*(M.eta+ell/2)+iv('.849')/2-iv('.517'))
    C('pivot positive',M.pivot)
    C('pivot range',iv(SMAX)/c.GRID-M.pivot)
    C('positive rho',M.Y-M.lam*M.pivot)
    C('pivot side',iv('.01320')-M.pivot)
    left=iv(SMIN)/c.GRID
    Q=iv(QMAX)/c.QGRID
    rho=E*Q
    (beta,gb),(chi,gc)=c.roots(c.point(M,left,Q))
    C('static cut',rho-M.Y+la*left)
    C('contact cut',chi-c.D(M.eta))
    C('contact slope',dot(gc,t)-la*dot(gc,n))
    C('contact normal',dot(gc,n))
    C('B slope',-dot(gb,t))
    C('B normal',dot(gb,n))
    C('B bound',iv('.04616')+beta)
    C('distance left',sq(iv('.00642'))-sq(left)-sq(rho))
    C('distance right',iv('.04445')-M.pivot)
    C('distance negative',iv('.00642')-iv('.0012'))
    s=iv('.01320')
    rho0=iv('.0002103')
    C('F price',rho0-M.Y+s*la)
    c0,g=c.roots(c.locate(M,s,rho0))[1]
    rate=dot(g,t)-la*dot(g,n)
    C('F slope',rate)
    C('F normal',dot(g,n))
    C('F derivative',M.X1-M.X0*la+M.Bc*rate)
    C('F height',c0-iv('.13055'))
    for st,B,d in (('.0326',iv('.0174'),iv('.126437')),
                   ('.032835',iv('.0185'),iv('.126415')),
                   ('.0344',M.b0-iv('.015'),iv('.12628')),
                   ('.0389277',iv('.0315'),a+iv('.000673')),
                   ('.0393782',iv('.0325'),a+iv('.00063'))):
        x=iv(st)
        (b,gb),(chi,gc)=c.roots(c.locate(M,x,M.Y-x*la))
        slope=dot(gc,c.rot(M.m))/dot(gb,c.rot(M.m))
        C('d slope '+st,-slope)
        C('d cone '+st,dot(sub(gc,c.mul(slope,gb)),n))
        C('d yield '+st,chi+slope*(B-b)-d)
    # Ordinary image of a point violating only the added support.
    C('A_m',au)
    C('B_m',aw)
    C('h0',M.h0-iv('.009'))
    C('h d',M.an)
    C('h z',M.bn)
    C('tU',iv('.17')-dot(t,M.U).ab())
    C('rough',65-M.cost-24-p*iv('.75'))
    C('h_t',dot(n,M.U)-65*E+(t[0]+t[1]/(2*r))*iv('.13738')-t[1]*iv('.13055')/r-iv('.4'))
    C('motion',dot(n,M.U)-65*E-la*iv('.75')-(au+aw)/2+iv('.12'))
    C('rotation',iv('.4')-iv('.7905')*cD)
    C('regular',c.SCALE*la*iv('.4')-cD*iv('.12')/2)
    C('positive Q',1-iv('15.58')*(la+cD))
    coarse=iv('1.80')
    C('ceiling',coarse*(1-iv('15.58')*la)-M.cost)
    C('independent',iv('.009')-iv('15.58')*E*coarse)
    # The other quantities in the original screen are unchanged or tightened.
    width=iv(SMAX)/c.GRID
    C('static lower',dot(M.U,c.v)+c.half-width-rho)
    C('static upper',iv('.95')-dot(M.U,c.v)-c.half-width-rho)
    C('third dot k',1-sq(dot(M.U,c.w)+c.half-left*dot(t,c.w))-sq(iv('.055')))
    C('third dot w',dot(M.U,c.w)+c.half-width-rho)
    C('third axis',dot(t,c.w))
    C('third normal',dot(n,c.w))
    return C.stats

def shifted(c,M):
    iv,dot,r,half,sq=c.iv,c.dot,c.r,c.half,c.sq
    C=c.Tests()
    shift=c.SHIFT
    allowance=iv('.0014')
    left,right=iv(SMIN)/c.GRID,iv(SMAX)/c.GRID
    top=iv(QMAX)/c.QGRID
    No=c.mirror(M.nS)
    Nr=c.turn(((1-sq(shift))/(1+sq(shift)),2*shift/(1+sq(shift))),No)
    c.zero(dot(Nr,Nr)-1)
    C('positive angle',Nr[1]-No[1])
    C('positive cosine',Nr[0])
    for tag,u in (('first',No),('last',Nr)):
        Z=c.face(M,u)
        y=c.point(M,iv(0),top)
        (beta,gb),(chi,gc)=c.roots(y)
        f=dot(Z.nS,y)+Z.sn*(beta-Z.d-c.Dprime(Z.c)*(chi-Z.c))-half
        df=c.add(Z.nS,c.add(c.mul(Z.sn,gb),c.mul(Z.Bc,gc)))
        G=-dot(df,M.t)
        C('normal '+tag,dot(df,M.n))
        C('budget '+tag,f+c.least(G*left,G*right)+allowance)
    C('positive harmonic',half-allowance)
    co=c.hull(No[0],Nr[0])
    si=c.hull(No[1],Nr[1])
    A=c.face(M,(co,si))
    C('positive H',dot(A.H,c.k))
    C('vertical H',-A.H[1]-iv('.48'))
    C('alpha',A.alpha-iv('.79'))
    C('mu',A.mu)
    C('decomposition',1-sq(c.CAP)*half-c.CAP/iv('.48'))
    C('sine',si-iv('.098'))
    C('cosine',co-iv('.99'))
    for sl,sh,suffix in ((left,iv('.0035'),'L'),(iv('.0035'),right,'R')):
        ys=[c.point(M,s,q) for s in (sl,sh) for q in (iv(0),top)]
        xs=[c.mirror(y) for y in ys]
        X=c.hull(*(p[0] for p in xs))
        Y=c.hull(*(p[1] for p in xs))
        Bs=[-c.roots(y)[0][0] for y in ys]
        Cs=[c.roots(y)[1][0] for y in ys]
        (rb,gb),_=c.roots(c.point(M,sl,top))
        _,(rc,gc)=c.roots(c.point(M,sh,top))
        C('B tangent s '+suffix,-dot(gb,M.t))
        C('B tangent q '+suffix,dot(gb,M.n))
        C('c tangent s '+suffix,dot(gc,M.t))
        C('c tangent q '+suffix,dot(gc,M.n))
        B=c.hull(-rb,*Bs)
        chi=c.hull(rc,*Cs)
        d=A.d+c.Dprime(A.c)*(chi-A.c)
        tu=half-co*X-si*Y
        tv=-half+co*half-si*B
        DR=-si*X+co*Y+(tv-tu/2)/r
        CR=B*co+si*half+(tv-2*tu)/(2*r)
        BR=d*co-si*half+(tu+tv)/(2*r)
        C('d positive '+suffix,DR-(2*allowance).root())
        C('transport '+suffix,-M.S['p'][1]*(DR-M.a)-M.S['p'][0]*allowance)
        C('c upper '+suffix,M.a-CR-allowance/r)
        C('b positive '+suffix,BR-(co/si+half/r)*allowance)
        C('b upper '+suffix,M.a-57*c.E-BR-(1/(si*A.alpha)+half/r)*allowance)
        XX=co*half-si*c.span('.13055','.1425')-tu
        YY=si*half+co*c.span('.13055','.1425')+(tv-tu/2)/r
        C('q image '+suffix,dot(M.S['q'],(XX,YY))-half-iv('.0000330'))
    C('v bound',r*iv('.58')-half-allowance)
    A=c.face(M,Nr)
    eps=c.E/(M.a+r/3)
    weight=-(A.sn-eps*A.n0[0])*c.Dprime(A.c)
    C('share',1-c.SHARE-iv('3.06')*c.CAP*M.m[1]/(r*weight))
    c.changed(M,A)
    return A,C.stats

def row(c,M,A,lo,hi,low,Q,*,local=False):
    iv,E,dot,d=c.iv,c.E,c.dot,c.Dprime(c.SEED)
    F,G,H=c.tangent(M,A,lo)
    c.inside(H,0,'3.06','support derivative')
    q0=c.REFERENCE+(F+c.least(iv(0),G*(hi-lo)))/(E*H)
    if q0.l>Q.h:
        return 'tilt'
    (beta,gb),_=c.roots(c.point(M,lo,Q))
    _,(chi,gc)=c.roots(c.point(M,hi,Q))
    c.inside(-dot(gb,M.t),0,100,'B slope')
    c.inside(dot(gb,M.n),0,100,'B normal')
    c.inside(dot(gc,M.t),0,100,'c slope')
    c.inside(dot(gc,M.n),0,100,'c normal')
    b=-beta
    z2=M.Da-chi
    c.inside(b,'.0174','.04616','B')
    if z2.h<(M.Da-c.D(M.eta)).l:
        return 'height'
    c.inside(z2,0,'.014','height range')
    err=E*H*c.lib.pos(Q-q0)
    eps=E/(M.a+c.r/3)
    chargeB=(1+eps/(2*c.r))*A.sn
    chargeC=-(A.sn-eps*A.n0[0])*d
    corners=[c.roots(c.point(M,s,q)) for s in (lo,hi) for q in (low,Q)]
    Bmin=c.hull(*[-u[0] for u,_ in corners])-err/chargeB
    zmin=c.hull(*[M.Da-v[0] for _,v in corners])-err/chargeC
    z1=c.greatest(M.Da-c.D(M.eta),zmin)
    if z1.l>z2.h:
        return 'height'
    if Bmin.l>=iv('.0304').h and z2.h<=iv('.0061').l and c.third(M,b,z2):
        return 'third'
    box=NS(B=b,zmin=c.I(z1.l,z1.l),zmax=z2)
    pay,xmin=c.price(M,lo,hi,Q,box)
    share=c.SHARE
    if local:
        share=1-H*M.m[1]*c.CAP/(c.r*chargeC)
        need(share.l>=c.SHARE.h and share.h<c.iv(1).l,'local share')
    return q0+share*c.lib.pos(low-q0)+M.scale*lo+pay-M.cost

def scan(c,M,A,*,local=False):
    pieces=((0,360000),(360000,460000),(460000,500000),(500000,QMAX))
    pending=[(i,min(i+4000,SMAX),j,l,0)
             for i in reversed(range(SMIN,SMAX,4000)) for j,l in pieces]
    initial=len(pending)
    total=Counter()
    worst=None
    while pending:
        i,h,j,l,depth=pending.pop()
        if total['tried']%64==0:
            c.stop()
        need(total['tried']<3000,'point budget')
        total['tried']+=1
        lo,hi=c.iv(i)/c.GRID,c.iv(h)/c.GRID
        low,Q=c.iv(j)/c.QGRID,c.iv(l)/c.QGRID
        result=row(c,M,A,lo,hi,low,Q,local=local)
        if type(result) is str:
            total[result]+=1
        elif result.l>0:
            total['paid']+=1
            if worst is None or result.l<worst[0]:
                worst=(result.l,[i,h,j,l],result.rep())
        else:
            need(depth<50 and (h-i>1 or l-j>1),('unresolved',i,h,j,l,result.rep()))
            if h-i>1 and (l-j==1 or (h-i)*10>=l-j):
                m=(i+h)//2
                pending.extend(((i,m,j,l,depth+1),(m,h,j,l,depth+1)))
            else:
                m=(j+l)//2
                pending.extend(((i,h,j,m,depth+1),(i,h,m,l,depth+1)))
            total['split']+=1
    need(total['tried']==initial+2*total['split'],'closed tree')
    need(sum(total[s] for s in ('paid','tilt','third','height'))==initial+total['split'],'all leaves')
    need(worst is not None,'positive price')
    return dict(counts=dict(total),worst=worst[1:],initial=initial)

def integer(c,M,K=10**26):
    need(type(K) is int and K>0,'row scale')
    x,y=M.m
    b=c.dot(M.m,M.U)-M.Y
    S=c.iv(1).l
    a=x.l*K//S
    d=y.l*K//S
    h=-((-(b.h+x.h+y.h)*K)//S)-a-d
    need((h+a+d)*S>=(b.h+x.h+y.h)*K and a*S<=x.l*K and d*S<=y.l*K,'row outward')
    return [a,d,h]

def verify(upper):
    c,e=get(upper)
    M=build(c)
    s=screen(c,e,M)
    A,t=shifted(c,M)
    report=scan(c,M,A)
    report.update(checks=[len(s),len(t)],line=integer(c,M),Y=M.Y.rep())
    return report

if __name__=='__main__':
    upper=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else next(
        (Path(__file__).resolve().parents[3]/'outputs').glob('Lebesgue-*499*41249*/Upper255'))
    print(json.dumps(verify(upper),sort_keys=True))
