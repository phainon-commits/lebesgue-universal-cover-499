"""Outward checks for SPIN106 and the optional SPIN107 refinement."""
from pathlib import Path
from fractions import Fraction as F
import json
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import spin104 as base
import spin105 as grid
from spin104 import (iv,sq,span,half,sub,add,dot,mul,N,L,D,Dprime,k,w,v,j,r,
                     middle,require,inside,E,TILT,QUAD,SIN2,U,MAIN,stop)
# B_lo, B_hi, rho, alpha, Wmax, zeta, s_lo, x_lo, d-a
PANELS=[
    ('.0315','.032','.805','12.65','.001067','.00102','.004','.003','.00066'),
    ('.032','.033','.850','9.07','.000721','.00120','.0039','.00285','.00060'),
    ('.033','.0352','.940','5.20','.000337','.00140','.0038','.00250','.000549'),
    ('.0352','.0415','.987','3.67','.000182','.00150','.00327','.00203','0')]
FIRST={106:144,107:140}
RULES={106:[2350,2400,2450,2493,2537,2580]+[2600]*10,
       107:[2310,2346,2382,2419,2455,2492,2528,2565]+[2600]*12}
TOP=iv('.00260')
RHO=iv('.991')
ANGLE=iv('.00235')
COEFF=iv('.75015')
PRIME=iv('2.416')
RHS=iv('.6968')

class Tests:
    def __init__(self):
        self.stats={}
    def __call__(self,key,gap):
        require(key not in self.stats,('duplicate',key))
        inside(gap,0,100,key)
        self.stats[key]=gap.rep()
    def equal(self,key,x,y):
        require(x.l==x.h==y.l==y.h,key)

def entry(C,S,edition,top=TOP):
    a=S['a']
    Da=D(a)
    l=iv(F(FIRST[edition],2000))
    h=iv('.08')
    high=edition==107
    factor=iv('2.06' if high else '2.10')
    slope=-Dprime(span('.1398','.1425'))
    cmin=Da-top
    C('entry c',cmin-iv('.1398'))
    C('entry d',iv('.129')-D(cmin))
    C('entry C',-S['p'][1]*(cmin-a)-iv('.0068'))
    C('entry x',iv('.0006')-dot(S['n'],k)*(iv('.129')-a))
    C('central upper',S['d']-iv('.0087')-iv('.133'))
    C('central gap',S['d']-iv('.129')-iv('.012'))
    C('weak direction',iv('.0053')-iv('3.05')*iv('.589')*E)
    C('constant D lower',Da-a-iv('.01710'))
    C('constant D upper',iv('.01711')-Da+a)
    C('rate lower',slope-iv('.9'))
    C('rate upper',factor-1-slope)
    C('rate at a',-Dprime(a)-iv('.94'))
    C('maximum Da',iv('.1425')-Da)
    C('eta intercept',(r/3)/(r/3+a)-3*E-RHS)
    C('eta slope',PRIME-1/(r/3+a))
    C('eta positive',RHS-PRIME*(iv('.110')+factor*top))
    C('radius condition',l-2*top)
    data=base.sign_data(S)
    nS,Bc,d0,_,sd,_=data
    C('sigma',sd-iv('.0986'))
    C('sigma ceiling',iv('.099')-sd)
    C('nS w',dot(nS,w)-iv('.995'))
    C('K0 lower',sd+Bc-iv('.2022'))
    C('K0 upper',iv('.203')-sd-Bc)
    C('angle U',Da-d0-iv('.0003'))
    mU=sub(S['U'],L(d0))
    C('contact U w',dot(mU,w))
    C('contact U k min',dot(mU,k))
    C('contact U k max',iv('.070')-dot(mU,k))
    C('angle derivative',iv('.070')-1/iv('14.294'))
    tan=iv('.030' if high else '.028')
    C('static tangent',tan-iv('.099')+iv('.995')*l)
    C('static sign',iv('.0986')*iv('.015')-iv('.203')*iv('.0023')-
      tan*(2*h*(iv('.14134')-iv('.1398'))).root()-iv('.00053' if high else '.00056'))
    project,branch=base.criterion(data,l,h,top)
    C('project',project+half+iv('.472')*156*E-iv('.523' if high else '.524'))
    C('sign direct',branch)
    C('movement origin',half+(2*a-Da)/(2*r)-iv('.5624'))
    C.equal('sine scaling',COEFF,3*SIN2/2)
    return l

def speed(b,z,x):
    return E*(RHS-PRIME*b)-iv('.751')*sq(x)-(b-iv('.01710')+iv('2.10')*z+iv('.000087'))*x

def small(C,S,edition,l,T):
    C('movement loss',T-iv('.434')-half/l)
    C('movement monotonic',iv('.5624')-iv('.006')*T-iv('.41'))
    a=S['a']
    b=iv('.0315')
    d=grid.d_floor(S,b)
    C('low d',d-a-iv('.00068'))
    C('low z',D(a)-D(a+iv('.00068'))-iv('.00064'))
    C('low chord',S['b']-b-iv('.0053'))
    C('low clipped',speed(b,iv('.00064'),iv('.003')))
    C('low derivative',1-iv('.5624')*iv('.003')*iv('2.1')/(b-iv('.01710'))-iv('.74'))
    floor=iv('.00226' if edition==106 else '.002258')
    C('low depth',iv('.00064')+iv('.5624')*iv('.003')-T*sq(iv('.003'))-floor)
    bands=[('.072','.00260','.00110' if edition==106 else '.00111','.000028','.031')]
    if edition==107:bands.append(('.070','.00246','.00092','.000017','.033'))
    for ll,rad,z,p,t in bands:
        i,rad,z,p,t=map(iv,(ll,rad,z,p,t))
        key='low '+ll+' '
        C(key+'z',z-iv('.00064')-(rad-floor)/iv('.74'))
        C(key+'p',p-iv('.08')*(rad-floor))
        C(key+'t',t-iv('.099')+iv('.995')*(i-iv('.003')))
        C(key+'g',iv('.0986')*iv('.0053')+iv('.2022')*iv('.0003')-iv('.203')*z-
          t*(iv('.073')-i)-p-t*(2*p).root())

def turn(C,S,prefix,lo,hi,rat,alpha,W,smax,dx):
    a=S['a']
    Da=D(a)
    rho=iv(rat)
    C(prefix+'slope',alpha-iv(grid.beta_of(F(rat))))
    C(prefix+'cap',W-E*(iv('.48712')*alpha-iv('.87333')*rho)/iv('.51277'))
    C(prefix+'root',dx*smax-COEFF*sq(smax)-rho*E)
    C(prefix+'tilt',iv('.99970')-rho-TILT*((half+(Da+hi)/(2*r))*smax+
                                        (a+1/(2*r))*SIN2*sq(smax)))
    C(prefix+'cprime',iv('.123')-hi-(iv('1.5')+(2*Da-lo)/(2*r))*smax-
                                      iv('.75')/r*SIN2*sq(smax))
    C(prefix+'dprime',Da-smax-a)
    C(prefix+'spin slope',half+(iv('.1398')-2*hi)/(2*r)-2*QUAD*smax)

def four(C,S,T,rows=PANELS):
    a=S['a']
    Da=D(a)
    H=sub(N(a),(half,Da))
    C('H j',iv('.48712')-dot(H,j))
    C('H v',-dot(H,v)-iv('.87333'))
    C('H y',-H[1]-iv('.51277'))
    endpoint=iv('.0315')
    require(len(rows)==4,'four panels')
    for i,raw in enumerate(rows):
        stop()
        key='panel '+str(i)+' '
        lo,hi,rho,alpha,W,z,s,x,shift=map(iv,raw)
        C.equal('endpoints',endpoint,lo)
        endpoint=hi
        C(key+'span',hi-lo)
        if i<3:
            C(key+'d',grid.d_floor(S,hi)-a-shift)
            dx=lo-iv('.01711')+iv('1.9')*shift
            smax=iv('.010')
        else:
            dx=grid.least(lo+a+iv('.00051')-D(a+iv('.00051')),S['b']+a-Da)
            smax=iv('.0076')
        turn(C,S,key,lo,hi,raw[2],alpha,W,smax,dx)
        C(key+'root lower',rho*E-(hi-iv('.01710')+iv('2.10')*z)*s-COEFF*sq(s))
        C(key+'coverage',(half+(iv('.1398')-2*hi)/(2*r))*s-W-QUAD*sq(s)-z)
        require(0<s.l<=s.h<smax.l and 0<x.l<=x.h<=iv('.003').l,key+'angles')
        C(key+'motion',speed(hi,z,x))
        C(key+'clearance',z+iv('.5624')*x-T*sq(x)-TOP)
    C.equal('terminal B',endpoint,iv('.0415'))

def long_turn(C,S,edition,smax=iv('.005')):
    a=S['a']
    Da=D(a)
    lo=iv('.0415')
    hi=iv('.110')
    high=edition==107
    rate=iv('2.06' if high else '2.1')
    W=iv('.000167')
    turn(C,S,'long ',lo,hi,'.991',iv('3.53'),W,smax,lo-iv('.01711'))
    C('first K',half+(iv('.1398')-iv('.088'))/(2*r)-iv('.529'))
    C('first delta',RHO*E-iv('.029')*iv('.0031')-COEFF*sq(iv('.0031')))
    C('first spin',iv('.529')*iv('.0031')-W-QUAD*sq(iv('.0031'))-iv('.001'))
    for i,b,z,eta in [(1,lo,iv('.001'),iv('.598')),(2,iv('.044'),iv(0),iv('.592'))]:
        C('eta max '+str(i),eta-(r/3-b)/(r/3+a))
        C('small root '+str(i),iv('.00375')*(b+rate*z-iv('.01710'))-RHO*E)
        C('small speed '+str(i),ANGLE*(b-iv('.01711')+iv('.000137')+z)-eta*E)
    C('K slope',iv('1.155')-1/r)
    C('K intercept',half+Da/(2*r)-iv('.5822'))
    C('K bound',half+iv('.1398')/(2*r)-QUAD*iv('.00375')-iv('.5756'))
    C('K positive',iv('.5756')-iv('1.155')*(hi+rate*TOP))
    C('max speed',iv('.003')-ANGLE)
    C('long D truncation',iv('.01710')-COEFF*iv('.00375')-iv('.01428'))
    C('long q truncation',iv('.01710')-iv('.000087')-iv('.751')*ANGLE-iv('.01524'))
    C('residual',iv('.0002815')-W-iv('1.155')*RHO*E)

def dual(C,S,edition,weight):
    high=edition==107
    b0=iv('.0415')
    Amin=iv('.25')-r*iv('.110')
    Amax=iv('.25')-r*b0
    Hmin=r/2-iv('.055')+iv('.1398')
    Hmax=r/2-b0/2+D(S['a'])
    C('vector A',Amin)
    C('vector H',Hmin)
    C('dual self',iv('.90')-1+Amin*(1-sq(iv('.08'))).root()-iv('.08')*Hmax)
    C('dual tangent',iv('.572')-Hmax-iv('.08')*Amax)
    C('dual denominator',1-iv('.90')*weight*iv('.08'))
    charge=iv('.00349' if high else '.00538')
    C('price square',charge-sq(weight*iv('.572'))/(2*(1-iv('.90')*weight*iv('.08'))))
    if high:
        A0,t,cos0,offset,slope,K,rate=map(iv,('.207','.067','.99776','.015324',
                                                  '.37631','1.3923','2.06'))
        C.equal('contact lambda',iv('.070')-iv('.003'),t)
        C('linear in lambda',Hmin+Amin*t-iv('.527'))
    else:
        A0,t,cos0,offset,slope,K,rate=map(iv,('.21','.07065','.99751','.013037',
                                                  '.37167','1.4012','2.10'))
        C.equal('contact lambda',iv('.073')-ANGLE,t)
        C('derivative lower',Hmin-iv('.517'))
        C('derivative upper',iv('.58')-Hmax-Amax*iv('.08'))
    C('cosine bound',cos0-1+sq(t)/2)
    c=cos0-A0
    h=iv('.55')+t
    C('H baseline',r/2+D(S['a'])-iv('.5754314'))
    C('linear offset',offset-c/4+h*iv('.5754314')-(sq(A0)+sq(iv('.55')))/2)
    C('linear coefficient',r*c-h/2-slope)
    C('linear z',K-h-slope*rate)
    C('positive z',1-weight*K)
    return 1-weight*K,weight*slope,weight*offset,charge

def final106(C,S,T,aim=iv('.00245')):
    omega=iv('.18')
    a,b,c,d=dual(C,S,106,omega)
    C('16 first',RHO*E*(iv('.5756')-iv('1.155')*iv('.01428'))-iv('.00005540'))
    C('17 first',iv('.5624')-T*ANGLE-iv('.5450'))
    C('17 q',iv('.5450')*E*(RHS-PRIME*iv('.01524'))-iv('.00003596'))
    C('17 offset',iv('.0001317')-iv('.5450')*E*PRIME)
    C.equal('z exact',a,iv('.747784'))
    C('20 first',a*iv('.00005540')-iv('.00004142'))
    C('20 slope',b-iv('.06690'))
    C('20 offset',iv('.0030817')-a*iv('.0002815')-iv('.0001317')-c-d*iv('.073'))
    C('Jensen',iv('.00004142')*iv('.01428')+iv('.00003596')*iv('.01524')-
                 iv('.00007738')*iv('.01472'))
    C.equal('Jensen mass',iv('.00004142')+iv('.00003596'),iv('.00007738'))
    C('AM-GM',iv('.00007738')*iv('.06690')-sq(iv('.002275')))
    grade=2*iv('.002275')+iv('.06690')*iv('.01472')-iv('.0030817')
    C('constant bound',grade-iv('.002453'))
    C('target',grade-aim)
    C('short derivative',iv('.100')-omega*iv('.58')+d)
    C('long derivative',omega*iv('.517')-d-iv('.087'))
    return grade.rep()[0]

def final107(C,S,T,aim=iv('.00231')):
    omega=iv('.145')
    a,b,c,d=dual(C,S,107,omega)
    P=E*PRIME
    C('spin curvature',QUAD-iv('1.155')*COEFF)
    C('spin linear',iv('.5822')-iv('1.155')*iv('.01710')-
      (QUAD-iv('1.155')*COEFF)*iv('.00375')-iv('.56065'))
    C.equal('q intercept',iv('.01710')-iv('.000087'),iv('.017013'))
    C('q constant',iv('.017013')+iv('.751')*P-iv('.01719'))
    C('q numerator',E*RHS-iv('.017013')*P-iv('.751')*sq(P)-iv('.00006552'))
    C.equal('z exact',a,iv('.7981165'))
    C('V decomposition',b-iv('.032')-iv('.0225'))
    C('s share',a*iv('.56065')-iv('.032')*COEFF-iv('.4234'))
    C('x share',iv('.5624')-omega*iv('.527')-T*ANGLE-iv('.0225')*iv('.751')-iv('.4512'))
    C('s square',iv('.4234')*iv('.032')*RHO*E-sq(iv('.0011587')))
    C('x square',iv('.4512')*iv('.0225')*iv('.00006552')-sq(iv('.0008155')))
    C('spin intercept',iv('.00022468')-a*iv('.0002815'))
    C('joint intercept',iv('.0000151')+omega*iv('.527')*iv('.003')-d*iv('.070'))
    C('tangent derivative',omega*iv('.527')-d-iv('.0729'))
    grade=(2*(iv('.0011587')+iv('.0008155'))+iv('.032')*iv('.01710')+
           iv('.0225')*iv('.01719')-iv('.00022468')-c-iv('.0000151')-iv('.4512')*P)
    C('constant bound',grade-iv('.002311'))
    C('target',grade-aim)
    return grade.rep()[0]

def linear(edition):
    if edition==106:
        return [('.00245','.100','.073'),('.00245','.087','.073')]
    return [('.00231','.0729','.070')]

def price(edition,ell):
    return min([F('.00260')]+[F(c)+F(s)*(ell-F(t)) for c,s,t in linear(edition)])

def rows_for(edition):
    return [[i,int(price(edition,F(i,2000))*10**6)] for i in range(FIRST[edition],160)]

def bind(rows,edition):
    require(type(rows)is list and len(rows)==160-FIRST[edition],'row count')
    require(all(F(s)>0 for _,s,_ in linear(edition)),'slope orientation')
    require(F('.00260')<=95*F('.0001'),'RIGHT90 ceiling')
    breakpoint=F('.073') if edition==106 else F('.070')
    c,s,t=map(F,linear(edition)[-1])
    clip=t+(F('.00260')-c)/s
    require(breakpoint<clip<F('.080') and price(edition,clip)==F('.00260'),'clip point')
    if edition==106:
        require(price(edition,breakpoint)==F('.00245'),'central join')
    else:
        require(price(edition,F('.072'))<=F('.00246'),'low B split')
    for i,row in enumerate(rows,FIRST[edition]):
        require(type(row)is list and len(row)==2 and all(type(x)is int for x in row),'row type')
        n,p=row
        require(i==n,'endpoint')
        lo,hi=F(i,2000),F(i+1,2000)
        require(F('.060')<=lo<hi<=F('.080'),'RIGHT90 domain')
        require(0<p<=2600 and F(p,10**6)<=price(edition,lo)<F(p+1,10**6),'left price')
        require(p==RULES[edition][i-FIRST[edition]],'known values')
        for t in (lo,hi,clip,breakpoint):
            if lo<=t<=hi:
                require(F(p,10**6)<=price(edition,t)<=95*F('.0001'),'closed interval')
    return str(clip)

def negative(S,edition,l,T,rows):
    done={}
    def fail(why,fn):
        try:fn()
        except ValueError as exc:
            require(why in str(exc),('unexpected negative branch',why,str(exc)))
            done[why]=True
        else:raise ValueError(('missed counterexample',why))
    fail('entry c',lambda:entry(Tests(),S,edition,iv('.003')))
    fail('movement loss',lambda:small(Tests(),S,edition,l,T-iv('.1')))
    bad=[list(row) for row in PANELS]
    bad[0][3]='12.60'
    fail('panel 0 slope',lambda:four(Tests(),S,T,bad))
    last=[list(row) for row in PANELS]
    last[-1][7]='.0021'
    fail('panel 3 motion',lambda:four(Tests(),S,T,last))
    fail('long root',lambda:long_turn(Tests(),S,edition,iv('.004')))
    fail('price square',lambda:dual(Tests(),S,edition,iv('.20')))
    finish=final106 if edition==106 else final107
    fail('target',lambda:finish(Tests(),S,T,iv('.00250')))
    fail('row count',lambda:bind(rows[:-1],edition))
    fail('row type',lambda:bind([[rows[0][0],True],*rows[1:]],edition))
    fail('endpoint',lambda:bind([rows[1],*rows[1:]],edition))
    fail('left price',lambda:bind([[rows[0][0],rows[0][1]+1],*rows[1:]],edition))
    return done

def verify(edition=106):
    require(type(edition)is int and edition in FIRST,'edition')
    S=middle()
    original=base.fixed(S)
    second=grid.fixed(S)
    C=Tests()
    T=iv('7.38' if edition==106 else '7.58')
    l=entry(C,S,edition)
    small(C,S,edition,l,T)
    four(C,S,T)
    long_turn(C,S,edition)
    grade=(final106 if edition==106 else final107)(C,S,T)
    rows=rows_for(edition)
    clip=bind(rows,edition)
    controls=negative(S,edition,l,T,rows)
    return dict(status='PASS',edition=edition,step='.0001',drop='.56',charge='.83',
                reach='156',cutoff='.0195',pieces=MAIN,first=FIRST[edition],last=160,
                denominator=2000,units=10**6,rows=rows,affine=[list(row) for row in linear(edition)],
                clip=clip,ceiling='.00260',panels=[list(row) for row in PANELS],constant=grade,
                checks=C.stats,base_checks=[len(original),len(second)],rejected=controls)

if __name__=='__main__':
    require(len(sys.argv)<=2,'usage: spin106.py [106|107]')
    print(json.dumps(verify(int(sys.argv[1]) if len(sys.argv)==2 else 106),
                     ensure_ascii=True,indent=2))
