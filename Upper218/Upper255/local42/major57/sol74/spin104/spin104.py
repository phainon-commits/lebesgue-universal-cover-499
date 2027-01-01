"""Additional support bands for e=.0001 via a third orientation of the left paired family.

The only new geometric input is the sine of the direction from w towards k.
All comparisons below use outward interval arithmetic over 10**37.
"""
from pathlib import Path
from fractions import Fraction as F
import sys, os, json
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]))
from verify57 import (iv,span,r,half,add,sub,mul,dot,norm,rot,turn,sy,mirror,
                      N,L,D,Dprime,v,w,j,k,inside,middle,require,zero,sq,I)
U=iv(1).l
E=iv('.0001')
ZMAX=iv('.002')
BMIN=iv('.0352')
BMAX=iv('.110')
CIRC=iv('.600')
INNER=iv('.5624')
CAP=iv('.000296')
QUAD=iv('1.344')
DEN=2000
FIRST=42
LAST=160
SCALE=10**6
TILT=iv('2.42')
RHO=iv('.987')
DROP=iv('4.50')
SPEED=iv('.0076')
SIN2=iv('.5001')
MAIN=[['0','156'],['.19556','85.036'],['.23674','72.722'],['.29347','60.476'],
      ['.35625','50.676'],['.41551','44.042'],['.45453','40.546'],['.86978','7.483'],
      ['.99613','3.361'],['.99892','3.2722']]

def stop():
    flag=os.environ.get('RESEARCH_GUARD_STOP_FILE')
    if flag and Path(flag).exists():raise SystemExit(75)

def fixed(S,sine=SPEED,drop=DROP,tilt=TILT,cap=CAP,quad=QUAD,circ=CIRC):
    a,b0,c0,q,p,n=(S[z]for z in ('a','b','c','q','p','n'))
    Da=D(a)
    lo=Da-ZMAX
    checks={}
    def test(key,x,low=0,high=100):
        require(key not in checks,key)
        inside(x,low,high,key)
        checks[key]=x.rep()
    test('band floor',lo,'.1404','.141')
    test('mirror d',D(lo),'.126','.12743')
    test('upper B',BMAX-a+156*E)
    test('upper d',D(lo)-a,0,'.0022')
    test('D rate',-Dprime(span('.1404','.1425')),'.9','1.1')
    test('static C',-p[1]*(lo-a),'.007')
    test('d-start',S['d'],'.142','.1421')
    test('weak X sign',S['d']-D(lo),'.014')
    test('small B slope',iv('.03')-81*E)
    test('small B endpoint',b0-BMIN,'.0016')
    test('small B shift',c0-a+iv('1.33')*E+(iv('.03')-81*E)*(b0-BMIN),'.000549')
    test('near b0 shift',c0-a+iv('1.33')*E,'.00051')
    test('small B weak',iv('.0595')-iv('19.04')*iv('.00181')-189*E,'.006')
    test('small B margin',iv('.015')-iv('3.05')*iv('.589')*E-iv('2.29')*iv('.0064'))
    test('small B radius',dot(n,k)*(iv('.12743')-a),0,'.0003')
    test('fourth angle sin',2*(mirror(S['U'])[1]-b0-c0),'.0986','.099')
    test('M4 contradiction',S['d']-iv('.0087')-iv('.12743'),'.005')
    test('sine conversion',1/(1+(1-sq(sine)).root()),0,SIN2)
    t=SIN2*sq(sine)
    x0=BMIN+a+iv('.00051')-D(a+iv('.00051'))
    x1=b0+a-Da
    test('root near b0',(x0*sine-3*t/2)/E-RHO)
    test('root above b0',(x1*sine-3*t/2)/E-RHO)
    test('tilt factor',tilt-1/(a+r/3))
    test('tilt second',iv('.00030')-E/(2*sq(a+r/3)))
    test('bbar loss',iv('.99970')-tilt*((half+(Da+BMAX)/(2*r))*sine+(a+1/(2*r))*t)-RHO)
    test('right short',RHO-iv(MAIN[-3][0])+(drop-iv(MAIN[-3][1]))*iv('.02'))
    test('right slope',drop-iv(MAIN[-1][1]))
    test('right short slope',iv(MAIN[-3][1])-drop)
    test('right long',RHO-iv(MAIN[-1][0])+(drop-iv(MAIN[-1][1]))*iv('.02'))
    H=sub(N(a),(half,Da))
    zero(norm(H)-1)
    test('E cost',cap-(half-dot(q,(half,Da)))/q[1])
    test('H_x',-H[0],'.85','.86')
    test('H_y',-H[1],'.512','.514')
    test('H_v',-dot(H,v),'.87','.88')
    test('H_j',dot(H,j),'.48','.49')
    test('dy loss',iv('1.01')-Da-iv('.75')/r)
    test('P cost',cap-E*(drop*dot(H,j)+RHO*dot(H,v))/(-H[1]))
    test('P curvature',quad-SIN2*(iv('1.01')+H[0]/H[1]))
    test('E curvature',quad-SIN2*(iv('1.01')+q[0]/q[1]))
    test('P slope',half+(lo-2*BMAX)/(2*r)-2*quad*sine,'.43')
    test('dprime',Da-sine-a,'.009')
    test('cprime',iv('.123')-BMAX-(iv('1.5')+(2*Da-BMIN)/(2*r))*sine-iv('.75')/r*t)
    test('old chord',(a-iv('.123'))*(dot(n,k)-E*iv('19.04'))-E*E*iv(221))
    test('old Gamma',(iv('.1417')-iv('.123'))*iv('.045')-iv('.000009')-2*E)
    test('all VP',lo-iv('.123'))
    test('A at Pl',dot(sy(turn(v,q)),add(L(Da),w)),'.49984')
    test('A k',dot(sy(turn(v,q)),k),'.527','.528')
    test('A w',dot(sy(turn(v,q)),w),'.849','.85')
    test('A tangent',iv('.527')*(1-sq(iv('.08'))).root()-iv('.85')*iv('.08'),'.45')
    test('paired movement floor',half+(2*a-Da)/(2*r),INNER)
    test('paired k remainder',iv('.434')-iv('.25015')*iv('1.5')/r-iv('.003')/12)
    test('movement derivative',INNER-2*iv('.003')*(iv('.434')+half/iv('.021')),'.41')
    test('q monotonic',1-INNER*E*30*iv('2.1')/(BMIN+a-Da),'.8')
    test('q discriminant',(r/3-BMAX)/(r/3+a)-3*E,'.42')
    A=iv('.25')-r*BMIN
    K=r/2-BMIN/2+Da
    test('two radius',circ-(sq(A)+sq(K)).root())
    test('A interval',iv('.25')-r*BMAX,'.15')
    test('K interval',r/2-BMAX/2+lo,'.51')
    test('angle sum',iv('.021')-iv('.003'),'.0179')
    test('gap B slope',r*((1-sq(iv('.08'))).root()-A)-(K+iv('.08'))/2,'.32')
    return checks

def speed_floor(a,Da,b,z):
    """Return the full certified speed lower bound, in radians."""
    dx=b+a-Da+iv('2.1')*z
    eta=(r/3-b)/(r/3+a)
    u=dx+E*iv('.87')
    g=eta-3*E
    x=2*E*g/(u+(sq(u)+4*E*iv('.751')*g).root())
    inside(x,'.0004','.004','positive speed')
    return I(min(x.l,iv('.003').l),min(x.h,iv('.003').h))

def spin_margin(a,Da,b,z):
    """Sufficient margin for the third pose on every 0<=Da-c<=z."""
    dx=b+a-Da+iv('2.1')*z
    s=2*E*RHO/(dx+(sq(dx)+6*SIN2*E*RHO).root())
    inside(s,'.0009',SPEED,'s lower bound')
    return s*(half+(Da-z-2*b)/(2*r))-CAP-QUAD*sq(s)-z

def segments(S):
    """b ranges from .0352 to .110 by closed cells. The left endpoint
    controls the two-disc loss. The right controls speed and spin."""
    a=S['a']
    Da=D(a)
    out=[]
    for pos in range(352,1100):
        if not pos%64:stop()
        lo=iv(pos)/10000
        hi=iv(pos+1)/10000
        left,right=0,2001
        while left+1<right:
            mid=(left+right)//2
            if spin_margin(a,Da,hi,iv(mid)/SCALE).l>0:left=mid
            else:right=mid
        z=iv(left)/SCALE
        m=spin_margin(a,Da,hi,z)
        require(m.l>0 and 0<z.l<=z.h<=ZMAX.l,('spin margin',pos))
        t=speed_floor(a,Da,hi,z)
        angle=E*(r/3-lo)/((r/3+a)*(lo+a-Da))
        tmax=I(min(angle.l,iv('.003').l),min(angle.h,iv('.003').h))
        inside(tmax,'.0004','.0031','angle cap')
        a0=iv('.25')-r*lo
        w0=r/2-lo/2+Da-ZMAX
        out.append((pos,z+INNER*t,sq(t),a0,w0,tmax,left,m.l))
    require(out[0][0]*U==BMIN.l*10000 and
            (out[-1][0]+1)*U==BMAX.h*10000 and len(out)==748,'B partition')
    return out

def movement(S,parts,l,h):
    """Lower bound for the radial loss divided by ell."""
    a=S['a']
    Da=D(a)
    T=iv('.434')+half/l
    small=Da-D(a+iv('.000549'))
    t=speed_floor(a,Da,BMIN,small)
    best=(small+INNER*t-T*sq(t)).l
    where=None
    for pos,start,t2,A,H,max_angle,_,_ in parts:
        value=(start-T*t2).l
        if value>=best:continue
        y=l-max_angle
        require(y.l>0,'positive angular difference')
        sine=y-sq(y)*y/6
        # sin(arcsin(ell)-theta) >= sine for this closed direction cell.
        gap=(sq(A)+sq(H))/2-A*(1-sq(sine)/2)+H*sine
        if gap.l>0:
            penalty=2*sq(gap)/sq(CIRC+(sq(CIRC)+2*gap).root())
            value+=(penalty/h).l
        if value<best:
            where=pos
            best=value
    require(best>0,'no guaranteed motion')
    return best,where

def sign_data(S):
    a,b0,c0,d0,U0=(S[tag] for tag in ('a','b','c','d','U'))
    Z=mirror(U0)
    n0=mul(2,(Z[0],Z[1]-b0-c0))
    zero(norm(n0)-1)
    nS=mirror(n0)
    Hstar=sub(L(c0),(-half,d0))
    Bc=-n0[1]*Hstar[1]/dot(Hstar,k)
    inside(n0[1],'.0986','.099','angle')
    inside(Bc,'.1036','.104','weight')
    inside(dot(nS,k),'.0986','.099','angle k')
    inside(dot(nS,w),'.995','1','angle w')
    return (nS,Bc,d0,U0,n0[1],D(a))

def criterion(data,l,h,radius):
    nS,Bc,d0,U0,sd,Da=data
    cmin=Da-radius
    project=iv('.49984')+l*(iv('.527')-iv('.85')*h/(1+(1-sq(h)).root())
                       -radius-iv('.528')*(2*radius/l).root())-half-iv('.472')*E*156
    if cmin.l>=iv('.14134').h:return project,None
    # A single bound at the maximum possible c works also for swapped Y.
    m=add(mul((1-sq(l)).root(),w),mul(l,k))
    tau=(2*h*(iv('.14134')-cmin)).root()
    gap=dot(nS,sub(add(L(cmin),m),U0))-dot(nS,rot(m)).ab()*tau
    gap+=iv('.015')*sd+Bc*(cmin-d0)
    return project,gap

def row(data,motion,i):
    l,h=iv(i)/DEN,iv(i+1)/DEN
    rad,where=motion
    # Common right-side interface irrespective of optional larger charges.
    ceiling=1050 if i<86 else 1300 if i<100 else 2000
    left,right=0,min(ceiling,rad*SCALE//U)+1
    while left+1<right:
        p=(left+right)//2
        margin,branch=criterion(data,l,h,iv(p)/SCALE)
        if margin.l>0 and (branch is None or branch.l>0):left=p
        else:right=p
    rm=iv(left)/SCALE
    margin,branch=criterion(data,l,h,rm)
    require(0<left<=ceiling and margin.l>0 and (branch is None or branch.l>0)
            and rm.h<=rad and rm.h<=ZMAX.l and l.l>2*rm.h,('end check',i))
    return [i,left],(margin.l,branch.l if branch is not None else None,rad-rm.h,where)

def bind(rows):
    require(type(rows)is list and len(rows)==LAST-FIRST,'row count')
    for i,pair in enumerate(rows,FIRST):
        require(type(pair)is list and len(pair)==2 and all(type(z)is int for z in pair),'row type')
        j,p=pair
        require(i==j,'gap in left endpoints')
        require(0<p<=2000,'price domain')
    return rows

def verify():
    S=middle()
    scalars=fixed(S)
    data=sign_data(S)
    parts=segments(S)
    accepted=[]
    margins=[]
    for i in range(FIRST,LAST):
        stop()
        motion=movement(S,parts,iv(i)/DEN,iv(i+1)/DEN)
        line,m=row(data,motion,i)
        accepted.append(line)
        margins.append(m)
    bind(accepted)
    signed=sum(m[1] is not None for m in margins)
    def least(col):
        vals=[(q[col],i)for i,q in enumerate(margins,FIRST)if q[col] is not None]
        if not vals:return None
        grade,i=min(vals)
        return dict(first=i,lower=I(grade,grade).rep()[0])
    controls=negative(S,accepted)
    return dict(status='PASS',step='.0001',drop='.56',charge='.83',reach='156',
                cutoff='.0195',pieces=MAIN,first=FIRST,last=LAST,denominator=DEN,
                units=SCALE,rows=accepted,checks=scalars,panels=len(parts),
                signed=signed,direct=len(margins)-signed,project=least(0),gX=least(1),
                movement=least(2),critical_B=[m[3]for m in margins],
                min_zeta=min(p[6]for p in parts),max_zeta=max(p[6]for p in parts),
                min_spin=I(min(p[7]for p in parts),min(p[7]for p in parts)).rep()[0],
                rejected=controls)

def negative(S,rows):
    passed={}
    def fail(reason,fn):
        try:fn()
        except ValueError as err:
            require(reason in str(err),('unexpected negative outcome',reason,str(err)))
            passed[reason]=True
        else:raise ValueError(('missed negative case',reason))
    fail('root near b0',lambda:fixed(S,sine=iv('.006')))
    fail('tilt factor',lambda:fixed(S,tilt=iv('2.4')))
    fail('E cost',lambda:fixed(S,cap=iv('.00029')))
    fail('P curvature',lambda:fixed(S,quad=iv('1.34')))
    fail('two radius',lambda:fixed(S,circ=iv('.599')))
    fail('right long',lambda:fixed(S,drop=iv('3.5')))
    fail('row count',lambda:bind(rows[:-1]))
    fail('row type',lambda:bind([[FIRST,True],*rows[1:]]))
    fail('gap in left endpoints',lambda:bind([rows[1],*rows[1:]]))
    fail('price domain',lambda:bind([[FIRST,2001],*rows[1:]]))
    return passed

if __name__=='__main__':
    print(json.dumps(verify(),ensure_ascii=True,indent=2))
