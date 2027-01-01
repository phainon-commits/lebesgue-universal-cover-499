"""Charge the ordinary w translation to a support at the critical angle.
Uses the outward interval arithmetic of spin129.
"""
from pathlib import Path
from types import SimpleNamespace as NS
from fractions import Fraction as Rat
import sys,json
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'local42/major57/sol74/spin127'))
import spin129 as old
from spin129 import (Tests,iv,I,E,r,k,w,j,v,dot,FLOOR,D,Dprime,sq,sub,half,point,roots,
                     rot,mul,phi,add,model,least,greatest,stop,middle,require,inside,
                     B_floor,trigger,N,L,zero,span,RATE)
U=iv(1).l
RHO=iv('.99890')
ALPHA=iv('3.273')
W0=iv('.000141')
PIVOT=iv('.045')
TILT=iv('5.50')
SHARE=iv('.90')
SCALE=iv('.999998')
FOUR=iv('.00030')
CAP=iv('.003')
FIX=iv('.0001')
def pos(t):
    return I(max(0,t.l),max(0,t.h))
def constants(M,rho=RHO,price=ALPHA,W=W0,part=SHARE):
    C=Tests()
    a=M.a;Da=M.Da
    C.equal('step',E,FIX)
    C.equal('pivot',M.pivot,PIVOT)
    C.equal('domain',30*E,CAP)
    # Coarse window before the sign split at 0.62.
    C('positive lower early',M.b0-iv('.015'))
    C('nstar v',dot(M.U,v)+half-iv('.009')-iv('.89')*E)
    C('nstar v upper',iv('.95')-dot(M.U,v)-half-iv('.009')-iv('.89')*E)
    C('nstar j',1-sq(iv('.95'))-sq(iv('.28')))
    C('ordinary drift',dot(M.n,M.U)-E*iv('.89')+(M.t[0]+M.t[1]/(2*r))*iv('.140789')
        -M.t[1]*iv('.132')/r-iv('.7903')*CAP-iv('.411'))
    C('negative floor',iv('.001514')-17*E*iv('.89'))
    C('late B',M.b0-iv('.015')-iv('.021'))
    C('qstar w',1-sq(dot(M.U,w)+half)-sq(iv('.065')))
    C('qstar w lower',dot(M.U,w)+half-iv('.009')-iv('.89')*E)
    C('qstar w ds',dot(M.t,w))
    C('qstar w dq',dot(M.n,w))
    C('transverse',iv('.99')-iv('.004')/iv('.28'))
    C('rate envelope',RATE+Dprime(Da))
    C('small side',B_floor(M,iv('0'))-iv('.0352'))
    C('small z',iv('.00130')-(Da-M.d0+iv('14.295')*E*iv('.62')))
    C('small trigger',trigger(M,iv('.039'),iv('.00130')))
    C('small B high',iv('.039')-M.b0-(iv('1.42')*17+iv('2.372'))*E*iv('.62'))
    for ident,left,right in (('low','.62','.63'),('high','.63','.89')):
        b=M.b0+(iv('1.42')*17+iv('2.372'))*E*iv(right)
        R=(r/3-b)/(r/3+a)
        den=b+a-Da+iv('.00075')
        H=M.h0+E*(iv('.411')*M.scale-iv('.055')*30)-17*E*iv(left)
        C('increasing '+ident,1-17*E*(M.scale+30))
        C('coarse denominator '+ident,den)
        C('coarse H '+ident,H)
        C('coarse z '+ident,M.bn*den-H*(1+RATE))
        C('coarse stage '+ident,iv(left)*(1-17*E*M.scale)+H*least(iv(30),R/den)-M.cost)
    # Charge paid out of F for the ordinary w offset.
    Hs=sub(L(M.c0),(-half,M.d0))
    zero(dot(Hs,Hs)-1)
    C('vertical',-Hs[1]-iv('.48'))
    C('sign upper',dot(Hs,k))
    C('crossing',1-sq(CAP)*half-CAP/iv('.48'))
    C('weight',M.Bc-iv('.103'))
    A=M.m[0]+M.m[1]/(2*r)
    B=M.m[1]/r
    C('new u',A)
    C('new w',B)
    C('spend',1-part-B*CAP*iv('3')/M.Bc)
    C('sine ratio',1-sq(CAP)/6-SCALE)
    C('cos ratio',half-sq(CAP)/24-iv('.49999'))
    C('cos coefficient',iv('.5')+(iv('.132')+a)/(2*r)-iv('.6481'))
    C('sine coefficient',SCALE*iv('.6481')-iv('.648'))
    C('regular u',1-E/(a+r/3)/(2*r)-iv('.999'))
    C('u dominated',iv('.999')/2-iv('.25'))
    # Third pose with a variable contact shortfall.
    H=sub(N(a),(half,Da))
    zero(dot(H,H)-1)
    C('j projection',dot(H,j))
    C('v projection',-dot(H,v))
    C('y projection',-H[1])
    C('third multiplier',iv('1.06')*dot(H,j)+H[1])
    C('third W',W-E*(price*dot(H,j)+rho*dot(H,v))/(-H[1]))
    C('tilt endpoints',iv('.99892')-rho)
    C('lower endpoint',rho-iv('.99613'))
    C('fan at top',price-iv('3.2722')-(iv('.99892')-rho)*iv('.0888')/iv('.00279'))
    C('equal tilt', (a+r/3)*(1-rho-FOUR)-price*E)
    C('slope goes left', (a+r/3)-iv('.413'))
    C('left fan',iv('.413')-iv('40')*E)
    C('fixed third cone',FOUR*E-half*sq(E/(a+r/3)))
    C('face projection',iv('.966')*iv('.66')-iv('.30'))
    C('old gamma',Da-iv('.010')-a)
    C('third c',iv('.123')-iv('.039')-(iv('1.5')+2*Da/(2*r))*iv('.010')
      -iv('.75')*iv('.5001')*sq(iv('.010'))/r)
    C('third maximum',iv('.038')-iv('.034')-iv('.00140'))
    C('reach', (iv('.034')+a-Da+iv('.0014'))*iv('.010')
      -iv('1.5')*iv('.5001')*sq(iv('.010'))-E)
    S=iv('.010')
    bmin=a-(half+(Da+iv('.039'))/(2*r))*S-(a+half/r)*iv('.5001')*sq(S)
    C('reach budget',(r/3+bmin)/(a+r/3)-FOUR-iv('.980'))
    C('root lower',iv('.980')*E-iv('.0003')*(iv('.039')+iv('.140789')-iv('.132')
      +iv('1.5')*iv('.5001')*iv('.010')))
    C('absorb',iv('.413')*iv('.0003')-E)
    C('third c sin',iv('.216')-iv('.5001')*(Da+iv('.25')/r))
    C('third c p',iv('2.26')-H[0]/H[1]-half/r)
    C('third C',iv('.36')-iv('.5001')*(half+E+(Da-iv('.034')+half/r)*S)
      -(Da+iv('.039'))/(2*r))
    C('third top',iv('.59')-half-Da/(2*r))
    C('third low',half+(Da-iv('.012')-2*iv('.039'))/(2*r)-iv('2.26')*iv('.012')-2*iv('.216')*S)
    C('third denominator',1-iv('2.26')*S)
    C('second fan slope',40*(iv('.99613')-iv('.900'))-(iv('6.4971128')-iv('3.361')))
    C('last fan slope',40*(iv('.99892')-iv('.99613'))-iv('.0888'))
    return C.stats

def screen(M):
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
    C('M4 static',iv('.89')*(1-17*E*M.scale)-M.cost)
    C('M4 original',iv('.89')*(1-17*E*M.slope)+M.GU)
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
    cuts={p:tangent(p) for p in ('.0395','.04085')}
    for num,plane in zip(('0315','0345','0345','0368'),('.0395','.0395','.04085','.04085'),strict=True):
        b=iv('.'+num)
        gap=M.b0-b
        cut=M.c0+iv('1.33')*E+(iv('.035')-81*E)*gap+iv('.99')*sq(gap)
        C('small d '+plane+' '+num,cuts[plane](b)-cut)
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
    C('weak X',iv('.0393')-M.b0-E*iv('.89')*(17*iv('1.42')+iv('2.372')))
    C('old IT',M.S['bt']-iv('.0393'))
    C('displacement cap',iv('.00373')-iv('.89')*E*18)
    C('initial upper',iv('.89')-M.cost)
    C('negative s',M.scale+iv('2.8'))
    C('positive s',iv('.032')*(M.scale+iv('2.8'))-M.cost)
    C('error coefficient',iv('.411')*M.scale-iv('.055')*30)
    C('rho denominator',1-17*E*(30+M.scale))
    C('rho falling',iv('.009')*(1-17*E*M.scale)-17*E*M.cost)
    C('rho upper',iv('.89')*(1-17*E*(iv('2.8')+M.scale))-M.cost+iv('.009')*iv('2.8'))
    C('q prior',iv('50')-iv('25')-24)
    # Tangent at s=.009 and rho=.89e.
    F,G,H=phi(M,iv('.009'),iv('.89'))
    C('window value',F)
    C('window slope',G)
    C('window rate',H)
    C('window B',M.sd*iv('.015')-(M.X1+iv('.971')*M.Bc)*iv('.009')
      -(M.X0+iv('14.295')*M.Bc)*E*iv('.89'))
    C('window c',M.d0-iv('.971')*iv('.009')-iv('14.295')*iv('.89')*E-iv('.132'))
    C('weak swapped old',M.d0-iv('.14134'))
    C('weak swapped cone',-M.X1-M.sd*dot(M.gb,M.t)-M.Bc*dot(M.gc,M.t))
    C('weak swapped sign',M.X0+M.sd*dot(M.gb,M.n)+M.Bc*dot(M.gc,M.n))
    return C.stats


def allowance(M,a,b,z):
    if a.l>=iv('.034').h:
        inside(b,'.0339','.039','lower B')
        inside(z,'0','.012','observation')
        K=half+(M.Da-z-2*b)/(2*r)
        W=W0
        R=iv('1.06')
        T=iv('.216')
        P=iv('2.26')
        # Upper bound on the angular equation as a function of sin(theta).
        A=b+z-M.Da+M.a-ALPHA*E+R*(z+W)
        B=iv('.36')-R*K
        C=R*T
        def margin(s):
            return RHO*E-s*(A+s*(B+C*s))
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


def row(M,lo,hi,low,Q):
    F,G,H=phi(M,lo,iv('.35'))
    inside(G,0,10,'F tangent s')
    inside(H,0,'3','F tangent q')
    q0=iv('.35')+(iv('.843')+F/E)/H
    if q0.l>Q.h:return 'q'
    # Tangents at opposite corners, with their signs checked at the chosen points.
    (rb,gb),_=roots(point(M,lo,Q))
    _,(rc,gc)=roots(point(M,hi,Q))
    inside(-dot(gb,M.t),0,100,'B tangent s')
    inside(dot(gb,M.n),0,100,'B tangent q')
    inside(dot(gc,M.t),0,100,'c tangent s')
    inside(dot(gc,M.n),0,100,'c tangent q')
    zmax=M.Da-rc
    b=-rb
    a=B_floor(M,hi,Q)
    if a.l>b.h:return 'B'
    zmin=allowance(M,a,b,zmax)
    if zmin.l>zmax.h:return 'z'
    inside(zmax,0,'.012','Z')
    inside(b,'.021','.039','B')
    au=M.m[0]+M.m[1]/(2*r);aw=M.m[1]/r
    inside(-M.t[1],0,1,'t_y')
    inside(-M.t[0]-M.t[1]/(2*r),0,2,'t_u')
    tangent=dot(M.n,M.U)-E*Q+(M.t[0]+M.t[1]/(2*r))*(M.a+RATE*zmax)-M.t[1]*(M.Da-zmax)/r
    inside(tangent,'.40',1,'tangent velocity')
    theta=iv('.49999')*(dot(M.n,M.U)-E*Q+E*M.scale*(dot(M.t,M.U)-hi)+(au+aw)/2)
    inside(theta-au/2,0,1,'curvature')
    base=M.h0+lo+E*M.scale*tangent
    R=(r/3-b)/(r/3+M.a)
    den=b-M.Da+M.a
    xmin=E*least(iv(30),R/(den+(1+RATE)*zmax+iv('.00075')))
    inside(xmin,0,'.00301','angle')
    # Cap at 30, cap at eta/D, and the saturation equation.
    pay=30*(SCALE*(base+M.bn*zmin)+CAP*(theta-au/2))
    price=E/(r/3+M.a)
    for z in (zmin,zmax):
        for dd in (iv(0),RATE*z):
            num=SCALE*(base+M.bn*z+M.an*dd)
            d=den+z+dd
            inside(d,'.001','.10','D denominator')
            pay=least(pay,R*(num+xmin*(theta-au/2))/d)
            for x in (xmin,CAP):
                d1=d+x/4-price*iv('.648')
                inside(d1,'.001','.10','tilt denominator')
                pay=least(pay,R*(num+x*theta)/d1)
    margin=q0+SHARE*pos(low-q0)+M.scale*lo+pay-M.cost
    return NS(margin=margin,B=b,A=a,zmin=zmin,zmax=zmax,q0=q0,xmin=xmin,pay=pay)

def record(g):
    return {k:v.rep() for k,v in vars(g).items()}

def scan(M,range_s=9000,range_q=62000,cap=36):
    require(range_s==9000 and range_q==62000,'cover')
    from collections import Counter
    pending=[(i,i+100,0,range_q,0)for i in reversed(range(0,range_s,100))]
    total=Counter()
    worst=None
    while pending:
        i,j0,k0,l,depth=pending.pop()
        if total['tried']%64==0:stop()
        total['tried']+=1
        # s = 1e-6 per tick, q = 1e-5. Refine more if necessary.
        out=row(M,iv(i)/10**6,iv(j0)/10**6,iv(k0)/10**5,iv(l)/10**5)
        if isinstance(out,str):
            total[out]+=1
            continue
        if out.margin.l>0:
            total['verified']+=1
            if worst is None or out.margin.l<worst[0]:
                worst=(out.margin.l,[i,j0,k0,l],record(out))
            continue
        require(depth<cap and (j0-i>1 or l-k0>1),('resolution',i,j0,k0,l,record(out)))
        if j0-i>1 and (l-k0==1 or (j0-i)*10>=l-k0):
            m=(i+j0)//2
            pending.extend(((i,m,k0,l,depth+1),(m,j0,k0,l,depth+1)))
        else:
            m=(k0+l)//2
            pending.extend(((i,j0,k0,m,depth+1),(i,j0,m,l,depth+1)))
        total['split']+=1
    require(worst and total['tried']==90+2*total['split'],'tree')
    return dict(ticks=[range_s,range_q],counts=dict(total),cell=worst[1],worst=worst[2])

def negative(S,M):
    errors=[]
    def deny(tag,test):
        try:test()
        except ValueError as exc:
            require(tag in str(exc),('wrong rejection',tag,str(exc)))
            errors.append(tag)
        else:raise ValueError(('accepted',tag))
    deny('pivot upper',lambda:screen(model(S,pivot=iv('.06'),tilt=M.tilt)))
    deny('equal tilt',lambda:constants(M,rho=iv('.99891')))
    deny('third W',lambda:constants(M,W=iv('.000140')))
    deny('spend',lambda:constants(M,part=iv('.95')))
    deny('fan at top',lambda:constants(M,price=iv('3.2725')))
    deny('cover',lambda:scan(M,range_s=8999))
    deny('static contact',lambda:screen(model(S,pivot=iv('.046'),tilt=M.tilt)))
    deny('support rate ceiling',lambda:screen(model(S,tilt=iv('7'))))
    deny('height',lambda:old.approve(M,0))
    return errors

def verify():
    S=middle()
    M=model(S,pivot=PIVOT,tilt=TILT)
    a=screen(M)
    b=constants(M)
    parts=scan(M)
    return dict(status='PASS',step=E.rep(),tilt=TILT.rep(),pivot=M.pivot.rep(),gu=M.GU.rep(),
           cost=M.cost.rep(),charge='.83',drop='.56',rate=M.scale.rep(),
           rho=RHO.rep(),alpha=ALPHA.rep(),W=W0.rep(),share=SHARE.rep(),
           screen=a,geometry=b,scan=parts,reject=negative(S,M))

if __name__=='__main__':
    print(json.dumps(verify(),ensure_ascii=True,sort_keys=True,indent=2))
