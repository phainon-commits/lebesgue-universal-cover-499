"""Longer chord. An extra inequality from mirrored static contact replaces older slack requirements. Exact outward estimates only, no polygon input."""
from pathlib import Path
from types import SimpleNamespace as NS
import sys
import json
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'spin104'))
from spin104 import (iv,sq,half,sub,add,mul,dot,rot,mirror,turn,sy,D,Dprime,L,N,k,w,v,j,r,
                     middle,require,inside,E,stop,sign_data,zero,I)
from spin106 import Tests
from verify57 import span,chart,det
from fractions import Fraction as Rat
from spin105 import least
FLOOR=iv('.125652')
PIVOT=iv('.045')
TILT=iv('3.20')
RATE=iv('1.054')
PROBE=iv('.310')
CELL=100000
COUNT=900
WITNESS=iv('.843')

def greatest(x,y):
    return I(max(x.l,y.l),max(x.h,y.h))

def coordinate(y,n,t):
    u=half+dot(y,n)
    d=(1-sq(u)).root()
    a=dot(y,t)-d
    return a,add(t,mul(u/d,n))

def roots(y):
    return coordinate(y,v,j),coordinate(y,w,k)

def model(S,pivot=PIVOT,tilt=TILT):
    a,n,U,h,g,b0,c0=(S[q] for q in ('a','n','U','h','g','b','c'))
    t=rot(n)
    Da=D(a)
    A2=3*a/r/(2*a-Da)+((r/3-a)/(r/3+a)-1)/r-iv('.56')
    GT=A2*dot(n,k)
    ratio=S['ratio']
    eta0=(r/3-b0)/(r/3+a)
    GU=(-S['rows']['Y_U'][1]*eta0-ratio*g*GT/(g+h)-S['lam']*iv('.83'))/(1+ratio*h/(g+h))
    slope=(GT-GU)/(h+g)
    cost=tilt*pivot-GU
    scale=slope+tilt
    m=add(n,mul(E*scale,t))
    A=mirror(S['q'])
    nS,Bc,d0,_,sd,_=sign_data(S)
    X0,X1=dot(nS,n),dot(nS,t)
    an=n[0]+n[1]/(2*r)
    bn=n[1]/r
    h0=dot(n,add((a,(a-2*Da)/(2*r)),rot(U)))
    (_,gb),(_,gc)=roots(U)
    return NS(**locals())

def point(M,s,q):
    return sub(sub(M.U,mul(s,M.t)),mul(E*q,M.n))

def phi(M,s,q):
    y=point(M,s,q)
    (b,gb),(c,gc)=roots(y)
    f=dot(M.nS,sub(y,M.U))+M.sd*(M.b0+b)+M.Bc*(c-M.d0)
    df=add(M.nS,add(mul(M.sd,gb),mul(M.Bc,gc)))
    return f,-dot(df,M.t),dot(df,M.n)

def preliminary(M):
    C=Tests()
    C('pivot lower',M.pivot)
    C('pivot upper',M.g+M.h-M.pivot)
    C('tilt',M.tilt)
    C('transverse new',dot(M.m,k))
    C('support rate',M.scale-iv('18.87'))
    C('support rate ceiling',iv('25')-M.scale)
    C('pay',M.cost)
    C('h0',M.h0-iv('.009'))
    C('h d',M.an)
    C('h z',M.bn)
    C('chord offset',iv('.17')-dot(M.U,M.t).ab())
    C('preliminary angle',iv('.411')-iv('.7903')*30*E-iv('.4'))
    C('preliminary error',iv('.4')*M.scale-iv('.055')*30)
    C('old error',iv('.416')-iv('.7903')*30*E-iv('.411'))
    C('cost floor',iv('25')-M.cost-iv('.75')*M.scale)
    C('M4 static',iv('.81')*(1-17*E*M.scale)-M.cost)
    C('M4 original',iv('.81')*(1-17*E*M.slope)+M.GU)
    C('move trend',1-17*30*E)
    C('move gain',iv('.009')-iv('.055')*30*E)
    C('TU covered',M.pivot*M.slope+M.GU)
    C('mirror qualifier',iv('.1422')-D(FLOOR))
    C('swapped negative',iv('.0006')-(iv('.129')-M.a)*dot(M.n,k))
    C('positive beta normal',dot(M.gb,M.n))
    # The new face is used simultaneously with the previous TU.
    z=point(M,M.pivot,-M.GU-M.slope*M.pivot)
    (_,gb),(c,gc)=roots(z)
    C('static contact',c-FLOOR)
    C('s classification',iv('.0451')-M.pivot)
    C('static tangent',dot(gc,M.t)-E*M.scale*dot(gc,M.n))
    C('static normal',dot(gc,M.n))
    C('static d',iv('.0002')-D(FLOOR)+M.d0)
    # A = positive multiple of the new m minus a positive multiple of w.
    t=dot(M.A,k)/dot(M.m,k)
    t2=t*dot(M.m,w)-dot(M.A,w)
    C('A positive',t)
    C('A subtract',t2)
    C('static projection',t*(dot(M.m,M.U)-E*M.cost)-half*t2-iv('.517'))
    C('static B',iv('.017')-iv('.472')*iv('.0156'))
    C('right motion',iv('.017')-iv('.009'))
    C('right C',-M.S['p'][1]*(FLOOR-M.a)-iv('.00015'))
    # Tangents give stronger information on the ranges of B where it matters.
    normal=rot(M.m)
    def tangent(arg):
        ss=iv(arg)
        (b,bg),(c,cg)=roots(point(M,ss,M.cost-ss*M.scale))
        cb=dot(cg,normal)/dot(bg,normal)
        C('tangent slope '+arg,-cb)
        C('tangent weight '+arg,dot(sub(cg,mul(cb,bg)),M.n))
        return lambda B:c+cb*(B-b)
    f0=tangent('.0344')
    f1=tangent('.04035')
    C('bL d',f0(M.b0-iv('.015'))-iv('.12646'))
    C('bL gap',iv('.14134')-D(iv('.12646')))
    C('small chart contact',f1(iv('.04'))-M.c0)
    for num in ('0315','0345','0352','0368'):
        b=iv('.'+num)
        gap=M.b0-b
        cut=M.c0+iv('1.33')*E+(iv('.035')-81*E)*gap+iv('.99')*sq(gap)
        C('small d '+num,f1(b)-cut)
    C('third near',f1(M.b0)-M.a-iv('.00051'))
    C('third tiny',f1(iv('.0352'))-M.a-iv('.000549'))
    C('large d',FLOOR-M.a-iv('3.41')*E)
    C('floor low',iv('.9499')*(iv('3.41')+iv('.588')*iv('4.5'))-
      iv('1.55')*E*sq(iv('4.5'))-iv('5.72'))
    C('floor small c',M.Da-iv('5.72')*E-iv('.14')-iv('.44')*30*E-iv('.7903')*sq(30*E))
    C('even c coverage',dot(M.gc,M.t)*17-dot(M.gc,M.n)-iv('2'))
    C('large B cone',iv('.04')-M.b0-(iv('1.42')*17+iv('2.372'))*iv('.0001'))
    C('B positive',dot(M.gb,M.n))
    C('w segment extended',-M.U[0]+M.t[0]*iv('.0451')-iv('.001'))
    C('axial y',-M.t[1])
    C('axis n',M.n[1])
    C('Belt near',FLOOR-M.a-iv('.00034'))
    C('Belt other',iv('.017')-iv('.010')-iv('3.5')*E)
    C('Belt speed',iv('.00034')-iv('2.64')*E)
    C('weak classification',M.g-iv('.032'))
    C('upper phi slope',-dot(M.gb,M.t)-iv('1.41'))
    C('lower phi slope',iv('1.42')+dot(M.gb,M.t))
    C('upper phi normal',iv('2.372')-dot(M.gb,M.n))
    C('lower chi slope',dot(M.gc,M.t))
    C('upper chi slope',iv('.971')-dot(M.gc,M.t))
    C('upper chi normal',iv('14.295')-dot(M.gc,M.n))
    C('weak edge cone',17*dot(M.gc,M.t)-dot(M.gc,M.n))
    C('weak X normal',dot(M.gc,M.n))
    C('weak X',iv('.039')-M.b0-E*iv('.81')*(17*iv('1.42')+iv('2.372')))
    C('old IT',M.S['bt']-iv('.039'))
    C('displacement cap',iv('.00373')-iv('.81')*E*18)
    C('initial upper',iv('.81')-M.cost)
    C('negative s',M.scale+iv('2.8'))
    C('positive s',iv('.032')*(M.scale+iv('2.8'))-M.cost)
    C('error coefficient',iv('.411')*M.scale-iv('.055')*30)
    C('rho upper',iv('.81')*(1-17*E*(30+M.scale))-M.cost+iv('.009')*iv('2.8'))
    C('q prior',iv('50')-iv('25')-24)
    # Tangent to the full convex expression at s=.009 and rho=.81e.
    F,G,H=phi(M,iv('.009'),iv('.81'))
    C('window value',F)
    C('window slope',G)
    C('window rate',H)
    C('window B',M.sd*iv('.015')-(M.X1+iv('.971')*M.Bc)*iv('.009')
      -(M.X0+iv('14.295')*M.Bc)*E*iv('.81'))
    C('window c',M.d0-iv('.971')*iv('.009')-iv('14.295')*iv('.81')*E-iv('.132'))
    C('weak swapped old',M.d0-iv('.14134'))
    C('weak swapped cone',-M.X1-M.sd*dot(M.gb,M.t)-M.Bc*dot(M.gc,M.t))
    C('weak swapped sign',M.X0+M.sd*dot(M.gb,M.n)+M.Bc*dot(M.gc,M.n))
    return C.stats

def ordinary(M):
    C=Tests()
    eta=(r/3-iv('.039'))/(r/3+M.a)
    for lo,L in (('.132',11),('.13935',17),('.1408',20)):
        bound=iv('.039')+D(iv(lo))-iv(lo)
        C('rate '+lo,eta-iv('705')*E-L*bound)
    c=M.d0-iv('14.295')*E*iv('.81')
    C('small s contact',c-iv('.1408'))
    C('mid s contact',c-iv('.971')*iv('.0015')-iv('.13935'))
    C('long s',iv('.62')-M.cost+iv('.009')*11+(11+M.scale)*iv('.0015'))
    C('mid s',iv('.62')-M.cost+iv('.009')*17)
    C('negative s',iv('.62')*(1-17*E*(M.scale+30))-M.cost+
      (iv('.009')+E*(iv('.4')*M.scale-iv('.055')*30))*20)
    C('w contact',1-sq(dot(M.U,w)+half)-sq(iv('.065')))
    C('w offset',dot(M.U,w)+half-iv('.009')-iv('.62')*E)
    C('w tangent',dot(M.t,w))
    C('w normal',dot(M.n,w))
    C('H slope',iv('.36')-iv('.5001')*(half+E+(M.Da-iv('.034')+half/r)*iv('.010'))-
      (M.Da+iv('.039'))/(2*r))
    C('bootstrap H',M.a+iv('.034')-M.Da-iv('3.27')*E-
      2*iv('.010')*(iv('1.06')*iv('.59')-iv('.36')))
    C('third cap',1-iv('2.26')*iv('.010'))
    C('third high',iv('.59')-half-M.Da/(2*r))
    C('third low',half+(M.Da-iv('.012')-2*iv('.039'))/(2*r)-
      iv('2.26')*iv('.012')-2*iv('.216')*iv('.010'))
    C('B projection positive',M.X1+iv('.971')*M.Bc)
    C('B projection slope',M.X0+iv('14.295')*M.Bc)
    C('D tangent',RATE+Dprime(M.Da))
    C('s cutoff B',B_floor(M,iv('0'))-iv('.0352'))
    C('third slope',half+(M.Da-iv('.00270')-2*iv('.039'))/(2*r)-2*iv('1.344')*iv('.010'))
    z0=M.Da-M.d0+iv('14.295')*E*iv('.62')
    C('s cutoff z',iv('.00130')-z0)
    C('s cutoff trigger',trigger(M,iv('.039'),iv('.00130')))
    C('minimum B',M.b0-iv('.015'))
    C('entry projection',iv('.039')-M.b0-iv('2.372')*E*iv('.62'))
    C('preimage slope',iv('2.416')-1/(M.a+r/3))
    C('nonnegative h',M.h0-E*iv('.81')*17)
    C('normal positive',dot(M.U,v)+half-iv('.009')-iv('.62')*E)
    C('normal v',iv('.95')-(dot(M.U,v)+half+iv('.009')+iv('.62')*E))
    C('normal j',1-sq(iv('.95'))-sq(iv('.28')))
    C('contact collinear',1-iv('.002')-iv('.004')/iv('.28'))
    C.equal('cells',iv(COUNT)/CELL,iv('.009'))
    C.equal('speed cap',iv('.00075'),E*30/4)
    return C.stats

def B_floor(M,s,Q=iv('.62')):
    return M.b0-((M.X1+iv('.971')*M.Bc)*s+
         (M.X0+iv('14.295')*M.Bc)*E*Q-WITNESS*E)/M.sd

def trigger(M,b,z):
    d=b-M.Da+M.a+(1+RATE)*z
    target=iv('.98')*E
    s=2*target/(d+(sq(d)+4*iv('.75015')*target).root())
    inside(s,0,'.010','trigger root')
    return (half+(M.Da-z-2*b)/(2*r))*s-iv('.000206')-iv('1.344')*sq(s)-z


BRACKETS=list(map(iv,('0','.35','.38','.44','.62')))

def allowance(M,a,b,z):
    if a.l>=iv('.034').h:
        inside(b,'.0339','.039','lower B')
        inside(z,'0','.012','observation')
        K=half+(M.Da-z-2*b)/(2*r)
        W=iv('.000206')
        R=iv('1.06')
        T=iv('.216')
        P=iv('2.26')
        # Upper bound on the angular equation as a function of sin(theta).
        A=b+z-M.Da+M.a-iv('3.27')*E+R*(z+W)
        B=iv('.36')-R*K
        C=R*T
        def margin(s):
            return iv('.980')*E-s*(A+s*(B+C*s))
        inside(A+2*B*iv('.010'),0,1,'angular derivative')
        inside(A,0,1,'angular start')
        low,high=0,10000
        while low+1<high:
            mid=(low+high)//2
            if margin(iv(mid)/10**6).l>0:low=mid
            else:high=mid
        s=iv(low)/10**6
        require(margin(s).l>0,'sine lower bound')
        return greatest(iv(0),((K-P*z)*s-W-T*sq(s))/(1-P*s))
    if a.l>=iv('.0325').h and b.h<=iv('.038').l:return iv('.00150')
    if a.l>=iv('.0315').h and b.h<=iv('.038').l:return iv('.00140')
    return iv('0')

def bound(M,i,low,Q):
    lo=iv(i)/CELL
    hi=iv(i+1)/CELL
    F,G,H=phi(M,lo,PROBE)
    inside(G,0,10,'phi tangent s')
    inside(H,0,10,'phi tangent rho')
    q=greatest(low,PROBE+(WITNESS+F/E)/H)
    zmax=M.Da-M.d0+iv('.971')*hi+iv('14.295')*E*Q
    b=M.b0-iv('1.41')*lo+iv('2.372')*E*Q
    a=B_floor(M,hi,Q)
    zmin=allowance(M,a,b,zmax)
    q=greatest(q,(zmin-zmax)/(iv('14.295')*E)+Q)
    if q.l>Q.h:return NS(i=i,v=q+1,q=q,b=b,a=a,z=zmin,t=iv(0))
    h=M.h0+lo+E*(iv('.411')*M.scale-iv('.055')*30)
    t=30*(h+M.bn*zmin)
    eta=(r/3-b)/(r/3+M.a)
    for z in (zmin,zmax):
        for dd in (iv('0'),RATE*z):
            f=b-M.Da+M.a+z+dd+iv('.00075')
            inside(f,0,1,'rate denominator')
            t=least(t,eta*(h+M.bn*z+M.an*dd)/f)
    return NS(i=i,v=q+M.scale*lo+t,q=q,b=b,a=a,z=zmin,t=t)

def envelope(M,brackets=BRACKETS):
    require(brackets[0].h==0 and brackets[-1].l==iv('.62').h,'bracket coverage')
    parts=[]
    lows=[]
    for low,high in zip(brackets[:-1],brackets[1:],strict=True):
        require(low.h<high.l,'bracket order')
        rows=[]
        for i in range(COUNT):
            if i%50==0:stop()
            rows.append(bound(M,i,low,high))
        row=min(rows,key=lambda x:x.v.l)
        parts.append(dict(Q=high.rep(),i=row.i,margin=(row.v-M.cost).rep(),q=row.q.rep(),
             upper_B=row.b.rep(),lower_B=row.a.rep(),z=row.z.rep(),motion=row.t.rep()))
        lows.append(row.v.l-M.cost.h)
    return min(lows),parts

def arcs(M,raw=None,bins=512):
    """Prove implication of old Gamma and VP from 112 (or actual c' for the short end)."""
    if raw is None:
        raw=json.loads((HERE.parent/'spin104'/'spin112.json').read_text(
            encoding='utf-8'))['endpoints']
    require(len(raw)==118 and all(len(v)==3 and all(type(k)is int and 0<k<=300000
        for k in v) for v in raw),'spin table')
    levels=[iv(min(pair[:2]))/10**8 for pair in raw]
    S=M.S
    details={}
    for tail,tag in ((False,'Gamma'),(True,'VP')):
        seen=0
        gap=iv(1)
        for i in range(bins):
            if i%32==0:stop()
            # Verify on closed parameter bins. Small tail directions use zero velocity.
            z=span(Rat(i,bins),Rat(i+1,bins))
            f=chart(S,z,tail)
            s,C,d=f['tx'][1],f['ty'][0],-f['ty'][2]
            den=s+C-d
            om=(r/3-s)/(r/3+M.a)/den
            M0=half+(2*C-d)/(2*r)
            if tail:
                m=sub(f['y'],L(M.Da))
                ell=dot(m,k)
                R=E*(om*M0-Dprime(M.a)*M.A2)
                if ell.h<iv('.0195').l: continue
            else:
                x,y=f['x'],f['y']
                # Shift to the centre of the same bin to bound the normal more tightly.
                x0=chart(S,iv(Rat(2*i+1,2*bins)),False)
                sh=span(Rat(-1,2*bins),Rat(1,2*bins))*f['sy']
                y=add(x0['y'],(sh,sh))
                mb,mc=sub(y,N(-s)),sub(y,L(d))
                pb,pc=dot(mb,j),dot(mc,k)
                xb,xc=sub(x,N(s)),sub(x,L(C))
                cp=(dot(xc,M.t)/dot(xc,k))/(dot(xb,M.t)/dot(xb,j))
                rs=-Dprime(d)
                A=-cp/rs*pc/pb
                W=1/(1+2*A*dot(mb,mc)+sq(A)).root()
                ell=(pc+A*dot(mb,k))*W
                lam=-A*W*det(mb,mc)
                inside(ell,'.045','.08','Gamma angle')
                inside((1+A*dot(mb,mc))*W,'.9','2','normal cosine')
                H=M0*ell+lam
                ax=dot(xc,k)*det(xb,M.n)/det(xb,xc)
                J=(M.GU+M.slope*dot(M.t,sub(M.U,x)))/ax
                alpha=W*pc/rs
                zeta=sq(lam)/(1+(1-sq(lam)).root())
                R=M.Da-d+(zeta+E*(om*H+alpha*J))/ell
            inside(ell,'.015','.08','old arc range')
            # Avoid relying on monotonicity of the tabulated prices.
            d0=iv(1).l
            z=ell*2000
            Ls=[levels[t] for t in range(118)
                if z.h>=(t+42)*d0 and z.l<=(t+43)*d0]
            if ell.l<=iv('.021').h:
                Ls.append(iv('5.72')*E)
            require(Ls,('no comparison arc',i,tag))
            v=min(Ls,key=lambda a:a.l)-R
            if v.l<gap.l:
                gap=v
                worst=dict(i=i,ell=ell.rep(),price=R.rep(),margin=gap.rep())
            seen+=1
        require(seen>0 and gap.l>0,(tag,seen,gap.rep()))
        details[tag]=dict(bins=bins,checked=seen,worst=worst)
    return details

def negative(S,M):
    fails=[]
    def expect(reason,f):
        try:f()
        except ValueError as exc:
            require(reason in str(exc),('unexpected control',reason,str(exc)))
            fails.append(reason)
        else:raise ValueError(('missed control',reason))
    for why,kw in (
       ('static contact',{'pivot':iv('.046')}),
       ('tilt',{'tilt':iv('0')}),
       ('pivot upper',{'pivot':iv('.06')}),
       ('support rate ceiling',{'tilt':iv('7')})):
        expect(why,lambda:preliminary(model(S,**({'tilt':M.tilt}|kw))))
    expect('spin table',lambda:arcs(M,[]))
    expect('height',lambda:approve(M,0))
    expect('bracket coverage',lambda:envelope(M,BRACKETS[1:]))
    expect('bracket order',lambda:envelope(M,[BRACKETS[0],*BRACKETS]))
    return fails

def approve(M,low):
    require(low>0,('height',low))
    return I(low,low).rep()[0]

def verify():
    S=middle()
    # Check the listed candidates in order using the same proof; the successful one
    # alone determines a single added support for the entire family.
    tests=[]
    for tilt in ('3.60','3.59','3.58','3.56','3.54','3.50','3.40','3.25','3.20','3.15','3.10','3.00','2.90','2.80','2.70','2.60','2.50'):
        M=model(S,tilt=iv(tilt))
        static=preliminary(M)
        motion=ordinary(M)
        low,cols=envelope(M)
        tests.append([tilt,I(low,low).rep()[0]])
        if low>0:break
    require(low>0,('no height',tests))
    comparison=arcs(M)
    return dict(status='PASS',step='.0001',charge='.83',drop='.56',slope=M.slope.rep(),
         gu=M.GU.rep(),pivot=M.pivot.rep(),tilt=M.tilt.rep(),checked=[COUNT,CELL,len(BRACKETS)-1],
         height=M.cost.rep(),margin=approve(M,low),static=static,motion=motion,
         segments=cols,arcs=comparison,profiles=tests,reject=negative(S,M))

if __name__=='__main__':
    print(json.dumps(verify(),ensure_ascii=True,indent=2))
