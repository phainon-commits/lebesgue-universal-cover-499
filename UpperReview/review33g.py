"""Independent lower estimates for the nonuniform upper-support prices.
Reference formulas in LEFT255V sections 2 and 6, EXTRA214, and WIDE218.
Only trial directions, multipliers and requested integer prices are inputs.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from review33geom import (Q, Box, iv, tick, need, pos, floor, ceil, sq, root, bmin, bmax,
                           stop, H, r, a, Da, D, L, M, N, norm, J, sub, add, dot, det,
                           k, v, j, w, p, e, eta, normal, top, top_line, old_line,
                           wide_interpolate)
I=iv
cap=I('.00765')
z0=I('.000635')
zmax=I('.00565')
start=I('.0304')
m0,t0=I('.563'),I('.370')
chi=I('2.054')
W=I('.000355')
O=I('.0122')
reach=57*e
slope=I('1.054')
dz=Da-a
Eb=p*(r/3-start)-3*sq(e)
hb=start-dz+I('.87')*e
g=I('.752')
sdelta=I('.99720')*e
sspace=dz+I('3.25')*e
bits=10**8

def derivative(t):
    return H-r*(I('.75')+r*t)/root(1-sq(I('.75')+r*t))

def cone(T,left,upper,price):
    # Two-circle inequality in the high-direction fallback (R 8).
    A=I('.527')
    term=A-I('.85')*upper/(1+root(1-upper*upper))-price-I('.528')*root(2*price/left)
    d=sub(L(Da),N(reach-a))
    w0=add((-d[0]/2,-d[1]/2), tuple(y*root(1/dot(d,d)-H*H) for y in J(d)))
    v0=add(w0,d)
    ang=dot(w0,k)
    z=det(v0,w0)
    C=H+(a+Da+I('.001'))/(2*r)
    B=2*a-Da-reach-I('.00135')
    data=C*dot(v0,j)-B*dot(v0,v)
    charge=I('3.84')*(data+I('.791')*e*I('3.84'))/(z*root(1-upper*upper))
    t=left-ang
    un=normal(upper)
    for req in (left-2*price, Da-I('.128')-price, Da-eta-price,term,
                left*term-I('.00016')-I('.472')*reach,
                ang,t,z-H,dot(w0,w)-I('.99'),dot(v0,j)-I('.45'),
                dot(v0,v)-I('.85'),det(v0,un),data,B,t-e*charge-price,
                t*t/2-e*charge*t-price*left):
        pos(req,'static or two disks')

def base(T):
    cmin=I('.1344')
    s2=I('.00890')
    z2=I('.0042')
    step=I('.00085')
    for x in (Da-I('.008')-cmin,cmin-eta,I('.13355')-D(cmin),
              T['d']-D(cmin),I('.0012')-dot(T['n'],k)*(D(cmin)-a),
              sq(I('.00642'))-sq(step)-sq(I('.0012')),
              -derivative(cmin)-1,dot(sub(L(cmin),M(D(cmin))),k)-I('.48'),
              slope+derivative(Da),Da-D(a+I('.000673'))-z0,
              Eb, Eb-cap*(hb+chi*z0+g*cap),
              1-m0*chi*sq(cap)/Eb-I('.57'),
              T['sd']-I('.08'),T['Bc'],dot(T['nS'],w),
              H+(2*eta-D(eta))/(2*r)-m0,
              t0-(I('.75')/r-I('.13055'))/2-cap/6,
              I('.970')*e-I('.021')*s2-I('.75015')*sq(s2),
              (H+(Da-z2-I('.078'))/(2*r))*s2-z2-W-I('1.347')*sq(s2),
              H-2*I('1.347')*O, I('.021')-p*(r/3-start)/cap,
              I('.039')-dz-I('.021'),
              sdelta, I('.413')*I('.00063')-e,
              H-I('.1165')/r-W/(2*r)-2*I('.216')*O):
        pos(x,'G invariant')
    for l,x,z,threshold in [(I('.082'),step,I('.008'),Da-cmin),
                             (I('.082'),cap,z2,Da-cmin),
                             (I('.075'),cap,z2,I('.008')),
                             (I('.033'),step,zmax,I('.0061'))]:
        tau=t0+H/l
        pos(m0-2*tau*cap,'movement')
        pos(z+x*(m0-tau*x)-threshold,'cutoff')
    for l,h,z in [('.033','.040','.00360'),('.040','.080','.00610'),
                  ('.075','.100','.008'),('.0895','.100','.0095')]:
        cone(T,I(l),I(h),I(z))

def reverse_test(T,l,z):
    # At s=cos(theta)=1-l*t, maximize C*s+sqrt(l*H)*sin(theta).
    cmin=Da-z
    u=I('.141346')-cmin
    if u.hi<0:return -u
    pos(u,'reverse u')
    b=normal(l)
    co=dot(T['nS'],b)
    C=T['sd']+T['Bc']-l*co
    H1=l*sq(det(T['nS'],b))
    y=1-l*u
    V=dot(T['nS'],sub(add(L(cmin),b),T['U']))+T['sd']*(T['b']-I('.0174'))+T['Bc']*(cmin-T['d'])
    for q in (co,C,y):pos(q,'reverse orientation')
    radius=root(C*C+l*H1)
    if (C-y*radius).hi<0:
        # The stationary cosine is to the left of the allowed arc.
        loss=root(H1*u*(2-l*u))-C*u
    else:
        loss=(radius-C)/l
    return V-loss

def force(m,T,dq,K,Q):
    # Recenter the rational function about a dyadic point. The search for
    # the point has no bearing on validity. Verify the global quadratic below.
    pos(dq*Q,'ordinary weight')
    l,h=0,1<<46
    while h-l>1:
        n=(l+h)//2
        x=cap*n/(1<<46)
        if ((m-2*T*x)*sq(x+p)-dq*Q).lo>=0:h=n
        else:l=n
    y=tick(cap*(l+h)/(1<<47))
    slope0=m-2*T*y-dq*Q/sq(y+p)
    curvature=dq*Q/((cap+p)*sq(y+p))-T
    pos(curvature,'coercivity')
    # Algebraic remainder = (x-y)^2*(dq*Q/((x+p)*(y+p)^2)-T).
    return (m-T*y)*y+dq*(K+Q/(y+p))-sq(slope0)/(4*curvature)

def ordinary(l,m,T,dq):
    # The minimum in delta_w is at one of its two extreme values.
    Q0=p*(r/3-dz)
    u=H/slope
    return bmin(force(m-dq/4,T,dq,dz+p/4,Q0-p*p/4),
                force(m+dq*u,T+H/l,dq,dz-p*u,Q0+p*p*u))

def third(omega,beta,trans,dq):
    b=H/r
    alpha=root(1-beta*beta)
    L0=r*alpha-H*beta
    lm=omega*L0-dq
    gam=1-omega*beta-chi*cap*dq/(cap+p)-lm
    J=H+b*Da
    t=b*lm+gam/r
    Z=lm*sdelta
    A1=lm*sspace-t*sdelta-gam*W
    A2=gam*(J-b*W)-I('.337')*lm-t*sspace
    A3=gam*(b*J-I('.216')*(1+b*O))+t*I('.337')
    for f in (lm,gam-I('1.06')*lm,trans-lm-I('2.26')*O*gam/(1-b*O),
              Z,A2,A3):pos(f,'third angle')
    # Use the tangent of Z/s + A1 + A2*s + A3*s^2 at a dyadic approximation.
    # The resulting affine function has its infimum at an endpoint.
    left,right=0,1<<54
    while right-left>1:
        k=(left+right)//2
        z=O*k/(1<<54)
        if (sq(z)*(A2+2*z*A3)-Z).lo>=0:right=k
        else:left=k
    y=tick(O*(left+right)/(1<<55))
    pos(y,'positive test abscissa')
    derivative=A2+2*A3*y-Z/sq(y)
    m=2*Z/y+A1-A3*sq(y)+bmin(0,O*derivative)
    pos(m,'third bound')
    return m

def project(l,beta,omega,tau,dq=None):
    alpha=root(1-sq(beta))
    k=r*alpha-beta/2
    sine=beta*root(1-sq(l))-alpha*l
    cosine=alpha*root(1-sq(l))+beta*l
    den=1-tau*l
    for val in (beta,1-beta,omega,1-omega,tau,1-tau,k-I('.25'),sine,den,
                1-omega*l,alpha/2+r*beta):
        pos(val,'angle of disks')
    c=omega*(-1-alpha/4+beta*(r/2+Da))+(omega*cosine-(sq(omega)+sq(tau))*l/2)/den
    linear=m0-omega*sine/den
    quad=t0+omega*cosine/(2*den)
    if dq is None:
        weight=omega*k
        fee=1-omega*beta-chi*cap*weight/(cap+p)
        pos(fee,'large z')
        return c+ordinary(l,linear,quad,weight)+fee*zmax
    t=1-cap/l-omega*beta
    pos(t*l-O*(1+omega*l),'transverse')
    pos(dq,'direction weight')
    return c+ordinary(l,linear,quad,dq)+third(omega,beta,t,dq)

def shared(T,l):
    ini=normal(l-cap)
    A=dot(T['nS'],ini)
    V=det(T['nS'],ini)
    R=(dot(T['nS'],normal(l))-A)/cap
    K=T['sd']+T['Bc']
    c=Da-z0
    G=dot(T['nS'],sub(add(L(c),ini),T['U']))+T['sd']*(T['b']-start)+T['Bc']*(c-T['d'])
    return A,V,R,K,G

def small(T,l,kind):
    A,V,R,K,G=shared(T,l)
    c=t0+H/l
    basic=z0+cap*(m0-c*cap)
    kappa=I('.57')
    if not kind:
        pos(T['sd']-l,'sine')
        L0=kappa/K
        return basic+L0*bmax(0,G-sq(V)/(2*(1/(L0*l)-1)))
    for q0 in (A,R):pos(q0,'projection')
    z1=I('.0038')
    x=Eb/(hb+g*cap+chi*z1)
    pos(cap-x,'active angle')
    credit=I(0)
    for _ in range(6):
        kappa=1-chi*x*x*(m0-credit-2*c*x)/Eb
        L0=kappa/K
        loss=1/(L0*l)-1
        budget=L0*R*(1+A/loss)
        used=credit
        credit=I('.9999')*budget
    for y in (loss,kappa,1-kappa,used,budget-used,m0-used-3*c*cap):
        pos(y,'rotation credit')
    f=bmin(basic,z1+x*(m0-c*x)+used*(cap-x)-kappa*(z1-z0))
    pos(G-sq(V)/(2*loss),'positive comparison')
    return f+L0*(G-sq(V)/(2*loss))

def wide_credit(T):
    l=I('.0895')
    A,V,R,K,G=shared(T,l)
    pos(A,'projection')
    pos(R,'chord')
    def pay(f,kappa,zeta):
        weight=kappa/K
        den=1/(weight*l)-1
        pos(den,'square weight')
        pos(weight*R*(1+A/den)-zeta,'budget')
        return f+weight*(G-sq(V)/(2*den))
    full=pay(z0+m0*cap-(t0+H/l)*sq(cap),I(1),I(0))
    n=1/l+H/r
    cmin=Da-zmax
    for term in (I('.87')*e-p*(H-(cmin+eta)/(2*r)),3*sq(e)-sq(p)/2,
                 1-p/(2*r)-I('.999'),I('.999')*n-1/r,n*g-H/r,
                 -derivative(cmin)-1,hb+chi*z0,Eb):
        pos(term,'W2')
    tau=g/r-(I('.75')/r+cmin)*(H-sq(cap)/24)+cap/6
    zeta=I('.08229')
    def mu(z):return H+(Da-z-2*start-I('1.74')*e)/(2*r)
    y=I('.00412')
    w=hb+chi*y
    x=(root(w*w+4*g*Eb)-w)/(2*g)
    # Implicit differentiation of x*(H+chi*z+h*x)-E=0.
    derivative_x=-chi*x/(w+2*g*x)
    kappa=1-x/(2*r)+derivative_x*(mu(y)-zeta-2*tau*x)
    for term in (tau,x,cap-x,kappa,1-kappa,mu(zmax)-zeta-2*tau*cap-n*(hb+chi*zmax+2*g*cap),
                 mu(zmax)-zeta-3*tau*cap-tau*g*sq(cap)*cap/Eb):
        pos(term,'W4')
    f=y+Eb/r+x*(mu(y)-tau*x)+zeta*(cap-x)-kappa*(y-z0)
    part=pay(f,kappa,zeta)
    low=bmin(part,full)
    pos(low-I('.0079815228'),'small B premise')
    return low,[floor(x,bits) for x in (part,full)]

def wide_trial(T,i,bound,witness,credit,version=218,weak=False):
    l=I(Q(i,2000))
    beta,omega,dq,tau0=map(I,witness)
    f=project(l,beta,omega,omega*tau0,dq)
    y=project(l,I('.61'),I('.25'),I('.2075'))
    if i>=179 and version==218:
        if weak:
            line=top_line(T,I('.006'))
        else:
            line=top_line(T)
        moving=wide_interpolate(i,179,credit,line)
        fixed=wide_interpolate(i,164,Da-I('.1344'),old_line(T))
        cap_units=950000
    else:
        moving=small(T,l,True)
        fixed=None
        cap_units=800000
    rev=reverse_test(T,l,bound)
    need(isinstance(bound,Q) and (bound*bits).denominator==1,"exact units")
    target=int(bound*bits)
    need(0<target<=cap_units,'price cap')
    tests=[(f,'ordinary'),(y,'large z'),(moving,'moving')]
    if fixed is not None:tests.append((fixed,'static'))
    for x,label in tests:
        need(floor(x,bits)>=target,('wide bound',i,label,floor(x,bits),target))
    pos(rev,'wide reverse')
    return [floor(x,bits) for x in (f,moving,y)]+[cap_units if fixed is None else floor(fixed,bits),floor(rev,10**20)]

def anchors(xs,i):
    for u,v in zip(xs,xs[1:]):
        if u[0]<=i<=v[0]:
            return tuple(Q((v[0]-i)*x+(i-u[0])*y,(v[0]-u[0])*10**7) for x,y in zip(u[1:],v[1:],strict=True))
    raise ValueError("anchor range")

def old_test(T,row):
    i,z,b,o,q=row
    l=I(Q(i,2000))
    beta,omega,dq=(I(Q(x,10**7)) for x in (b,o,q))
    need(66<=i<=160 and 0<z<=(360000 if i<80 else 610000),'old cap')
    pos(I('.25')-omega,'old omega')
    rev=reverse_test(T,l,I(Q(z,bits)))
    pos(rev,'contact reverse')
    f=project(l,beta,omega,I('.83')*omega,dq)
    sm=small(T,l,False)
    need(min(floor(x,bits)for x in (f,sm))>=z,('old projection',i))
    return [floor(x,bits) for x in (f,sm)]+[floor(rev,10**20)]

def all_points(T,rev,xs,extras,wide,version):
    need(version in (217,218),'version')
    need([row[0] for row in rev]==list(range(66,161)),'base domain')
    need(sorted(extras)==list(range(150,201)),'extra domain')
    if version==218:need(sorted(wide)==list(range(179,201)),'wide domain')
    need(all(type(t)is int for row in rev for t in row) and all(type(t)is int for row in xs for t in row),'integer input')
    for x in (extras,wide):
        need(all(type(i)is type(z)is int and z>0 for i,z in x.items()),'price table')
    base(T)
    credit,branches=wide_credit(T)
    initial={i:z for i,z,*w0 in rev}
    first={}
    mid={}
    last={}
    for row in rev:
        stop()
        first[row[0]]=old_test(T,row)
    for i,z in extras.items():
        stop()
        mid[i]=wide_trial(T,i,Q(z,bits),anchors(xs,i),credit,217)
        initial[i]=max(initial.get(i,0),z)
    checked=initial.copy()
    if version==218:
        for i,z in wide.items():
            stop()
            need(z>initial[i],'strict improvement')
            last[i]=wide_trial(T,i,Q(z,bits),anchors(xs,i),credit,218)
            checked[i]=z
        try:
            wide_trial(T,199,Q(wide[199],bits),anchors(xs,199),credit,218,True)
        except ValueError as ex:
            need(ex.args[0][:3]==('wide bound',199,'moving'),'wrong old endpoint rejection')
            weak=ex.args[0]
        else:raise ValueError("accepted weak endpoint")
        need(len(last)==22 and min(h[-1]for h in last.values())>0,'wide margins')
    else:weak=None
    return checked,dict(base=first,extended=mid,wide=last,branches=branches,weak=weak,
                        credit=credit.bounds(10**28),unit=bits,reverse_scale=10**20)
