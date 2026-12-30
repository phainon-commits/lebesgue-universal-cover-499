"""Stronger left support bands. All acceptance tests use outward integer intervals."""
from pathlib import Path
from fractions import Fraction as F
import sys
import json
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import spin104 as base
from spin104 import (iv,span,r,half,add,sub,mul,dot,rot,N,L,D,Dprime,v,w,j,k,
                     inside,middle,require,zero,sq,I,E,U,FIRST,LAST,SCALE,DEN,MAIN,
                     TILT,SIN2,QUAD,BMAX,stop,sign_data,criterion)
MAX_PRICE=2350
SMALL=iv('.0315')
HIGH=iv('.0352')
FAST=iv('.010')
SLOW=iv('.0076')
SHORT=iv('.805')
SLOPE_CAP=iv('1.10')
SELF=iv('.90')
GRID=10000
PADS=[(42,1050),(44,1150),(46,1350),(48,1600),(50,1800),
      (52,2000),(54,2300),(56,2350)]

def least(x,y):
    return I(min(x.l,y.l),min(x.h,y.h))

def d_floor(S,b):
    a,b0,c0=(S[q] for q in ('a','b','c'))
    if b.h<=iv('.0368').l:
        u=b0-b
        return c0+iv('1.33')*E+(iv('.035')-81*E)*u+iv('.99')*sq(u)
    return a+iv('1.37')*E

def d_panel(S,lo,hi):
    if lo.l>=iv('.062').h:return S['a']+iv('2.64')*E
    return d_floor(S,hi)

def beta_of(rho):
    for a1,a2 in zip(MAIN[-4:-1],MAIN[-3:],strict=True):
        h1,j1=map(F,a1)
        h2,j2=map(F,a2)
        if h1<=rho<h2:
            lam=(h2-rho)/(h2-h1)
            require(0<=lam<=1 and h1*lam+h2*(1-lam)==rho,'convex intercept')
            return lam*j1+(1-lam)*j2
    require(rho>=F(MAIN[-1][0]),'short intercept')
    return F(MAIN[-1][1])

def fixed(S,limit=MAX_PRICE,cut=SLOPE_CAP,short=SHORT,mu_pad=iv(0),self_bound=SELF):
    a,q,b0,c0,n=(S[t] for t in ('a','q','b','c','n'))
    Da=D(a)
    floor=Da-iv(limit)/SCALE
    checks={}
    def check(key,x,lo=0,hi=100):
        require(key not in checks,key)
        inside(x,lo,hi,key)
        checks[key]=x.rep()
    check('new floor',floor,'.1400')
    check('new mirror',D(floor),0,'.128')
    check('new static',-S['p'][1]*(floor-a),'.0069')
    check('weak radius',dot(n,k)*(iv('.128')-a),0,'.0004')
    check('M4 transfer',S['d']-iv('.0087')-iv('.128'),'.005')
    check('b0',b0,'.0368','.0369')
    check('bT',S['bt'],'.061','.062')
    check('d extension',d_floor(S,SMALL)-a,'.00068','.00070')
    check('D slope',-Dprime(span('.1400','.1425')),'.90','1.1')
    check('sine upper',1/(1+(1-sq(FAST)).root()),0,SIN2)
    d=d_floor(S,SMALL)
    check('short peak',((SMALL+d-D(d))*FAST-3*SIN2*sq(FAST)/2)/E-short)
    check('short tilt',iv('.99970')-TILT*((half+(Da+HIGH)/(2*r))*FAST+
          (a+1/(2*r))*SIN2*sq(FAST))-short)
    check('short dprime',Da-FAST-a,'.007')
    check('short cprime',iv('.123')-HIGH-(iv('1.5')+(2*Da-SMALL)/(2*r))*FAST-
          iv('.75')/r*SIN2*sq(FAST))
    check('spin monotonicity',half+(floor-2*BMAX)/(2*r)-2*QUAD*FAST,'.42')
    H=sub(N(a),(half,Da))
    mu=-dot(q,j)/dot(H,j)+mu_pad
    nu=dot(q,v)+mu*dot(H,v)
    check('E multiplier',mu,'.966','.971')
    check('E residual',nu,'.035','.039')
    for u0 in add(q,sub(mul(mu,H),mul(nu,v))):zero(u0)
    zero(dot(q,N(a))+half)
    check('E implication',iv('3.2722')*dot(H,j)+dot(H,v)-nu/mu,'.66')
    check('old gamma',(iv('.1417')-iv('.123'))*iv('.045')-iv('.000009')-2*E)
    check('new VP',floor-iv('.123'))
    gap=SMALL+a-Da
    check('dual monotonicity',1-iv('.58')*iv('.003')*iv('2.1')/gap-cut*iv('.64'),'.02')
    Hmax=r/2-SMALL/2+Da
    Amax=iv('.25')-r*SMALL
    check('dual gradient',Hmax+iv('.08'),0,'.64')
    check('dual B gradient',r*((1-sq(iv('.08'))).root()-Amax)-
          (Hmax+iv('.08'))/2,'.32')
    check('dual self',self_bound-1+(iv('.25')-r*BMAX)*(1-sq(iv('.08'))).root()-
          iv('.08')*Hmax)
    check('dual denominator',1-cut*iv('.08')*self_bound,'.90')
    check('motion derivative',iv('.5624')-iv('.006')*(iv('.434')+half/iv('.021')),'.41')
    check('minimum speed slope',half+(2*a-Da)/(2*r),'.5624')
    return checks

def options(S,blo,bhi,d):
    a=S['a']
    Da=D(a)
    H=sub(N(a),(half,Da))
    dx=blo+d-D(d)
    speed=FAST
    if bhi.h<=HIGH.l:
        ratio=F('.805')
    else:
        require(blo.l>=HIGH.h,'B boundary')
        speed=2*E/(dx+(sq(dx)-6*SIN2*E).root())
        inside(speed,'.0009',SLOW,'s upper')
        t=SIN2*sq(speed)
        loss=(half+(Da+bhi)/(2*r))*speed+(d+1/(2*r))*t-(d-a)
        inside(loss,0,'.006','tilt loss')
        usable=iv('.99970')-TILT*loss
        ratio=F((usable.l*SCALE)//U-1,SCALE)
        require(F('.987')<=ratio<F('.99970'),'tilt range')
        require(usable.l>iv(ratio).h,'tilt consistency')
    rho=iv(ratio)
    # At the upper endpoint the quadratic lower bound exceeds rho*E.
    require((dx*speed-3*SIN2*sq(speed)/2-rho*E).l>0,'end bracket')
    alpha=iv(beta_of(ratio))
    inside(alpha,'3.27','13','right envelope')
    cap=E*(alpha*dot(H,j)+rho*dot(H,v))/(-H[1])
    inside(cap,'.00013','.0011','H bound')
    return rho,alpha,cap

def spin_margin(a,Da,b,z,rho,cap):
    dx=b+D(Da-z)-Da+z
    s=2*E*rho/(dx+(sq(dx)+6*SIN2*E*rho).root())
    inside(s,'.0008',FAST,'s lower')
    return s*(half+(Da-z-2*b)/(2*r))-cap-QUAD*sq(s)-z

def motion_data(a,Da,b,z,d):
    dx=b+D(Da-z)-Da+z
    eta=(r/3-b)/(r/3+a)
    u0=dx+E*iv('.87')
    target=E*(eta-3*E)
    x=2*target/(u0+(sq(u0)+4*iv('.751')*target).root())
    inside(x,'.0004','.005','speed cap')
    x=least(x,iv('.003'))
    M=half+(2*d-Da+z)/(2*r)
    inside(M,'.5624','.58','motion slope')
    return z+M*x,sq(x)

def panels(S):
    a=S['a']
    Da=D(a)
    out=[]
    for i in range(315,1100):
        if not i%64:stop()
        blo=iv(i)/GRID
        bhi=iv(i+1)/GRID
        d=d_panel(S,blo,bhi)
        rho,alpha,cap=options(S,blo,bhi,d)
        left,right=0,MAX_PRICE+1
        while left+1<right:
            mid=(left+right)//2
            if spin_margin(a,Da,bhi,iv(mid)/SCALE,rho,cap).l>0:left=mid
            else:right=mid
        z=iv(left)/SCALE
        margin=spin_margin(a,Da,bhi,z,rho,cap)
        require(margin.l>0 and 0<left<=MAX_PRICE,('spin segment',i))
        start,t2=motion_data(a,Da,bhi,z,d)
        eta=(r/3-blo)/(r/3+a)
        max_angle=least(iv('.003'),E*eta/(blo+d-Da+z))
        inside(max_angle,'.0004','.0031','max angle')
        A=iv('.25')-r*blo
        K=r/2-blo/2+Da-z
        out.append((i,start,t2,A,K,max_angle,left,margin.l,rho,alpha,cap))
    require(out[0][0]*U==SMALL.l*GRID and
            (out[-1][0]+1)*U==BMAX.h*GRID and len(out)==785,'partition')
    d=d_floor(S,SMALL)
    z=Da-D(d)
    inside(z,'.00064','.00066','small retreat')
    return out,motion_data(a,Da,SMALL,z,d)

def floor_price(i):
    return max(val for t,val in PADS if t<=i)

def penalty(A,K,sin_min,h,cut=SLOPE_CAP):
    gap=(sq(A)+sq(K))/2-A*(1-sq(sin_min)/2)+K*sin_min
    if gap.l<=0:return 0
    tang=K+A*h
    den=(sq(tang)+2*SELF*gap).root()
    weight=least(cut*h,2*gap/(den*(den+tang)))
    require(0<weight.l and weight.h<=cut.h*h.h//U and (1-SELF*weight).l>0,
            'dual weight')
    price=(weight*gap-sq(weight*tang)/(2*(1-SELF*weight)))/h
    return max(0,price.l)

def motion(parts,small,l,h):
    T=iv('.434')+half/l
    best=(small[0]-T*small[1]).l
    where=None
    cosine=(1-sq(l)).root()
    for i,start,t2,A,K,max_angle,*_ in parts:
        now=(start-T*t2).l
        if now>=best:continue
        sin_min=l*(1-sq(max_angle)/2)-cosine*max_angle
        require(sin_min.l>0,'positive angular difference')
        now+=penalty(A,K,sin_min,h)
        if now<best:
            where=i
            best=now
    require(best>0,'positive movement')
    return best,where

def row(data,movement,i):
    l,h=iv(i)/DEN,iv(i+1)/DEN
    rad,where=movement
    upper=floor_price(i)
    low,high=0,min(upper,rad*SCALE//U)+1
    while low+1<high:
        p=(low+high)//2
        margin,branch=criterion(data,l,h,iv(p)/SCALE)
        if margin.l>0 and (branch is None or branch.l>0):low=p
        else:high=p
    radius=iv(low)/SCALE
    margin,branch=criterion(data,l,h,radius)
    require(0<low<=upper and margin.l>0 and (branch is None or branch.l>0) and
            radius.h<=rad and low<=MAX_PRICE and l.l>2*radius.h,('end check',i))
    return [i,low],(margin.l,branch.l if branch is not None else None,rad-radius.h,where)

def bind(rows,prior):
    require(type(rows)is list and len(rows)==LAST-FIRST,'row count')
    for i,pair in enumerate(rows,FIRST):
        require(type(pair)is list and len(pair)==2 and all(type(z)is int for z in pair),'row type')
        j,p=pair
        require(i==j,'gap in left endpoints')
        require(0<p<=floor_price(i)<=MAX_PRICE,'right limit')
        require(prior[i-FIRST][0]==i and p>=prior[i-FIRST][1],('old floor',i,p))
    return rows

def negative(S,rows,prior):
    passed={}
    def fail(why,fn):
        try:fn()
        except ValueError as err:
            require(why in str(err),('unexpected reject',why,str(err)))
            passed[why]=True
        else:raise ValueError(('missed counterexample',why))
    fail('new floor',lambda:fixed(S,limit=2500))
    fail('short peak',lambda:fixed(S,short=iv('.84')))
    fail('E multiplier',lambda:fixed(S,mu_pad=iv('.01')))
    fail('dual monotonicity',lambda:fixed(S,cut=iv('1.25')))
    fail('dual self',lambda:fixed(S,self_bound=iv('.88')))
    fail('short intercept',lambda:beta_of(F('.45')))
    fail('right limit',lambda:bind([[FIRST,1051],*rows[1:]],prior))
    fail('old floor',lambda:bind([[FIRST,1],*rows[1:]],prior))
    fail('row count',lambda:bind(rows[:-1],prior))
    fail('row type',lambda:bind([[FIRST,True],*rows[1:]],prior))
    fail('gap in left endpoints',lambda:bind([rows[1],*rows[1:]],prior))
    return passed

def verify():
    old=base.verify()
    require(old==json.loads((HERE/'spin104.json').read_text(encoding='utf-8')),'old certificate')
    S=middle()
    scalars=fixed(S)
    data=sign_data(S)
    pieces,small=panels(S)
    accepted=[]
    margins=[]
    for i in range(FIRST,LAST):
        stop()
        movement=motion(pieces,small,iv(i)/DEN,iv(i+1)/DEN)
        line,m=row(data,movement,i)
        accepted.append(line)
        margins.append(m)
    bind(accepted,old['rows'])
    signed=sum(m[1] is not None for m in margins)
    def minimum(col):
        vals=[(q[col],i) for i,q in enumerate(margins,FIRST) if q[col] is not None]
        if not vals:return None
        grade,i=min(vals)
        return dict(first=i,lower=I(grade,grade).rep()[0])
    def bounds(column):
        return I(min(p[column].l for p in pieces),max(p[column].h for p in pieces)).rep()
    controls=negative(S,accepted,old['rows'])
    stricter=sum(x[1]>y[1] for x,y in zip(accepted,old['rows'],strict=True))
    return dict(status='PASS',step='.0001',drop='.56',charge='.83',reach='156',
                cutoff='.0195',pieces=MAIN,first=FIRST,last=LAST,denominator=DEN,
                units=SCALE,rows=accepted,checks=scalars,panels=len(pieces),
                signed=signed,direct=len(margins)-signed,project=minimum(0),gX=minimum(1),
                movement=minimum(2),critical_B=[m[3] for m in margins],
                min_zeta=min(p[6] for p in pieces),max_zeta=max(p[6] for p in pieces),
                min_spin=I(min(p[7] for p in pieces),min(p[7] for p in pieces)).rep()[0],
                rho=bounds(8),alpha=bounds(9),cap=bounds(10),
                prior_rejected=len(old['rejected']),strict=stricter,rejected=controls)

if __name__=='__main__':
    print(json.dumps(verify(),ensure_ascii=True,indent=2))
