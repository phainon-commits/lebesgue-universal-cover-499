"""Independent check of the new top line, including the critical orientation.
Uses the same geometric argument as LEFT255V 2, 5, ENDPOINT214 and ENDPOINT215.
The subdivisions, contact derivatives and the tests of (46) and (48) differ.
"""
import sys,json,collections
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from review33geom import (iv as I,Box,Diff,Q,S,need,pos,stop,root,floor,ceil,tick,sq,
    dot,det,norm,reflect,J,mul,sub,add,bmax,bmin,a,Da,D,P,ga,px,H,L,N,M,r,v,w,k,j,e,eta,p,q,
    top,top_line,old_line)

Dmax=30*e
Ylo=I('-.00591')
Yhi=I('.00670')
Qtop=I('1.71')
lam=I('.0134')
prior=I('.008823')
shift=I('.00659')
rho=I('.99720')
alpha=I('3.25')
last=I('.01780')
slop=I('.0014')
W=I('.000355')
tau=I('.0022')
c0=I('.14')
d0=D(c0)
hf=sub(L(d0),M(c0))
hk=dot(hf,k)
der=hf[1]/hk
T0=a+r/3
zfloor=Da-D(eta)
movement=I('.648')
sinlower=I('.999990')
def Dtan(c):
    return d0+(c-c0)*der

def hull(*vs):
    return Box(min(x.lo for x in vs),max(x.hi for x in vs))

def both(y):
    return (dot(j,y)-root(1-sq(H+dot(v,y))),
            dot(k,y)-root(1-sq(H+dot(w,y))))

def tilt(c,s,z):
    # Algebraic addition by 2 arctan(z).
    u=1-sq(z)
    f=1+sq(z)
    return (u*c-2*z*s)/f,(u*s+2*z*c)/f

def at(U,n,t,s,d):
    return sub(sub(U,mul(s,t)),mul(d,n))

def rot0(T):
    return reflect(T['nS'])

def graph(y,angle):
    c,s=angle
    X,Z=reflect(y)
    b,g=both(y)
    d=Dtan(g)
    ua=H-(c*X+s*Z)
    va=-H+H*c+s*b
    f=-ua+s*(b-d)
    br=c*d-s*H+(ua+va)/(2*r)
    return f,f+p*(r/3+br)

def static(T,omega=shift):
    U,n,t=T['U'],T['n'],T['t']
    m,h=top_line(T,omega)
    Y=dot(m,U)-h
    m0,h0=old_line(T)
    def point(s,z):
        return at(U,n,t,s,z)
    cost=Y/e
    ell=dot(m,k)/norm(m)
    A=m[0]+m[1]/(2*r)
    B=m[1]/r
    an=n[0]+n[1]/(2*r)
    bn=n[1]/r
    trans=add((a,(a-2*Da)/(2*r)),J(U))
    hmin=dot(n,trans)
    Om=rot0(T)
    Ip=tilt(*Om,tau)
    tab={}
    def record(name,*values):
        for j0,x in enumerate(values):
            pos(x,(name,j0,x))
        tab[name]=[floor(x,10**20)for x in values]
    record('support',lam-prior,omega,Yhi-omega,dot(m0,U)-h0-prior*omega,
           dot(m,U)-dot(m,L(eta))-norm(m)-Y-I('.00015'),dot(m,w),
           ell-I('.1239'),I('.124')-ell,I('.527')*root(1-sq(ell))-I('.85')*ell,
           I('.527')*(eta+ell/2)+I('.849')/2-I('.517'))
    dmax=e*Qtop
    y=point(Diff(Ylo,1,0),Diff(dmax,0,1))
    b,g=both(y)
    record('static',dmax-Y+lam*Ylo,g.f-D(eta),-g.g+lam*g.h,-g.h,b.g,-b.h,
           b.f+I('.04616'),sq(I('.00642'))-sq(Ylo)-sq(dmax),
           norm(sub(U,T['R']))-omega)
    s=I('.01320')
    z=I('.0002103')
    _,g=both(point(Diff(s,1,0),Diff(z,0,1)))
    t0=-g.g+lam*g.h
    ns=T['nS']
    X1=dot(ns,t)
    X0=dot(ns,n)
    record('static B',s-omega,z-Y+lam*s,-g.h,t0,g.f-I('.13055'),X0,
           X1-X0*lam+T['Bc']*t0,
           (T['b']-I('.01743'))*Om[1]-X1*s-X0*z-T['Bc']*(T['d']-g.f))
    for smax,bmax0,dmin in [(I('.0326'),I('.0174'),I('.126437')),
                          (I('.032835'),I('.0185'),I('.126415')),
                          (I('.0344'),T['b']-I('.015'),I('.12628')),
                          (I('.0389277'),I('.0315'),a+I('.000673')),
                          (I('.0393782'),I('.0325'),a+I('.00063'))]:
        y=point(Diff(smax,1,0),Diff(Y-lam*smax,-lam,1))
        b,g=both(y)
        q0=g.g/b.g
        record('tangent '+str(floor(smax+I('5e-9'),10**8)),-q0,-g.h+q0*b.h,
               g.f+q0*(bmax0-b.f)-dmin)
    cmax=I('1.80')
    A0=add((I('.13738'),(I('.13738')-2*I('.13055'))/(2*r)),J(U))
    record('motion',A,B,an,bn,hmin-I('.009'),I('.17')-Box(0,dot(t,U).mag()),
           65-cost-24-lam*I('.75')/e,-t[0]-t[1]/(2*r),-t[1],
           dot(t,A0)-65*e-I('.4'),dot(n,U)-65*e-I('.75')*lam-(A+B)/2+I('.12'),
           I('.4')-I('.7905')*Dmax,sinlower*lam*I('.4')-I('.12')*Dmax/2,
           1-I('15.58')*(lam+Dmax),cmax*(1-I('15.58')*lam)-cost,
           I('.009')-I('15.58')*e*cmax,H-sq(Dmax)/24-I('.49999'),
           1-sq(Dmax)/6-sinlower)
    def project(direction):
        return dot(direction,U)+H-dot(direction,t)*hull(Ylo,Yhi)-dot(direction,n)*hull(I(0),dmax)
    record('sector',project(w),project(v),
           1-sq(project(w))-sq(I('.055')),1-sq(project(v))-sq(I('.28')),
           I('.0083')-p-Dmax,1-sq(Dmax)/2-Dmax*p-I('.0083')/I('.28'),
           1-p/(2*r)-I('.999'),sinlower*(H+(eta+I('.13055'))/(2*r))-movement,
           zfloor-I('.00063'))
    record('harmonic',Om[0],Om[1],Ip[0],Ip[1]-Om[1],Om[0]-Ip[0],H-slop,
           hk,-hf[1]-I('.48'),1-sq(Dmax)/2-Dmax/I('.48'),-der)
    for idx,angle in enumerate((Om,Ip)):
        y=point(Diff(I(0),1,0),Diff(dmax,0,1))
        f,_=graph(y,angle)
        record('endpoint '+str(idx),-f.h,f.f+slop+bmin(f.g*Ylo,f.g*Yhi))
    c,s=Ip
    cb=(1+p/(2*r))*s
    cc=-(s-p*c)*der
    B0=sub(N(a),(H,Da))
    record('critical',cb,cc,c+p*s+(s-p*c)*dot(hf,w)/hk,
           1-p/(2*r),1-I('.76')-I('3.06')*B*Dmax/cc,
           W-e*(alpha*dot(B0,j)+rho*dot(B0,v))/(-B0[1]),
           I('2.26')-H/r-B0[0]/B0[1],I('.55')-H-(Da-2*I('.0304'))/(2*r),
           1-sq(last)-sq(I('.999')),I('.999')-last/(2*r),H-Da-I('.25')/r,
           H-I('.04616')/r-H*last/I('.999'),a-alpha*e-(2*I('1.06')*I('.55')-H)*last+I('.0304')-Da,
           1-I('2.26')*last,Da-I('.0061')-I('.04616'),I('.413')*I('.00063')-e)
    return dict(U=U,n=n,t=t,A=A,B=B,an=an,bn=bn,m=m,Y=Y,cost=cost,hmin=hmin,om=Om,
                ip=Ip,cb=cb,cc=cc),tab

def split(l,h,k):
    def get(i):
        return l+(h-l)*i/k
    return [hull(get(i),get(i+1)) for i in range(k)]

def shifted(B,cs=16,cq=4,ct=4):
    U,n,t=B['U'],B['n'],B['t']
    target=[]
    for i in range(ct):
        l0,h0=tilt(*B['om'],tau*i/ct)
        l1,h1=tilt(*B['om'],tau*(i+1)/ct)
        target.append((hull(l0,l1),hull(h0,h1)))
    rects=0
    gaps=[]
    for ss in split(Ylo,Yhi,cs):
        stop()
        for qs in split(I(0),e*Qtop,cq):
            # Project first, enclose one affine form per direction.
            def z(dir0):
                return dot(dir0,U)-ss*dot(dir0,t)-qs*dot(dir0,n)
            x=z((-H,r))
            y=z((r,H))
            bar=root(1-sq(H+z(v)))-z(j)
            chi=z(k)-root(1-sq(H+z(w)))
            d=Dtan(chi)
            for co,sn in target:
                mu=sn/hk
                a0=co+mu*dot(hf,w)
                tu=H-co*x-sn*y
                tv=-H+co*H-sn*bar
                dh=co*y-sn*x+(tv-tu*H)/r
                ch=co*bar+sn*H+(tv-2*tu)/(2*r)
                bh=co*d-sn*H+(tu+tv)/(2*r)
                c=hull(I('.13055'),I('.1425'))
                z0=dot(q,(co*H-sn*c-tu,sn*H+co*c+(tv-tu*H)/r))
                cond=(mu,a0-I('.79'),co-I('.99'),sn-I('.098'),
                      dh-root(2*slop),ga*(dh-a)-px*slop,
                      a-ch-slop/r,bh-(co/sn+H/r)*slop,
                      a-57*e-bh-(1/(a0*sn)+H/r)*slop,
                      z0-H-I('.0000330'),r*I('.58')-H-slop)
                for idx,k0 in enumerate(cond):
                    pos(k0,('L (42)',idx,ss,qs,k0))
                gaps.append([floor(x,10**20)for x in cond])
                rects+=1
    need(rects==ct*cs*cq,'angle coverage')
    return dict(rectangles=rects,minima=[min(a) for a in zip(*gaps,strict=True)])

def upper(z):
    return Box(z.hi,z.hi)

def lower(z):
    return Box(z.lo,z.lo)

def third(b,z):
    # Find a strict separator by solving W1(S)=0 on its decreasing branch.
    # The separator is strictly checked, so the root is just a way of proposing it.
    c=Da-z
    K0=H+(c-2*b)/(2*r)
    f0=c+I('.25')/r
    g0=f0+z+W
    a0=sq(K0)+sq(f0)
    b0=K0*g0
    c0=(z+W)*(g0+f0)
    t=upper(c0/(b0+root(sq(b0)-a0*c0)))+I('1e-20')
    if t.lo<=0 or t.hi>=last.lo:return None
    C=root(1-sq(t))
    L0=1-C
    W1=z-K0*t+f0*L0+W
    residual=L0/2+t*(a-alpha*e+(b-c)*C+((b+c)*t+L0)/(2*r))-rho*e*C
    if W1.hi<0 and residual.hi<0:
        return (-W1,-residual)

def comparison(B,s,t,qhi,b,zl,zh,price):
    # Prove (48) after multiplication by each positive denominator.
    # The lower bound is deduced from all vertices of the quadrilateral at once.
    A=B['A']
    lam0=dot(B['n'],B['U'])-e*qhi
    c=Da-zh
    d=Dtan(c)
    T=B['t']
    h=lam0+T[0]*d+T[1]*(d-2*c)/(2*r)
    theta=I('.49999')*(lam0+lam*(dot(T,B['U'])-t)+(A+B['B'])/2)
    G=sinlower*(B['hmin']+s+lam*h)
    rate=(r/3-b)/T0
    d1=b+d-c
    d2=d1-movement*p
    for o in (rate,d1,d2,h-I('.40'),theta-A/2,G):
        pos(o,'comparison signs')
    smallest=lower(bmin(Dmax,e*rate/d1,2*(root(sq(d2)+e*rate)-d2)))
    pos(smallest,'minimum angle')
    loss=theta-A/2
    floorD=eta-a
    def base(z,y):
        return G+sinlower*(B['an']*y+B['bn']*z)
    def delta(y,v,x):
        return rate*y-price*(v+x)
    tests=[30*(base(zl,floorD)+Dmax*loss)-price]
    for z in (zl,zh):
        c=Da-z
        d=Dtan(c)
        pos(d-eta,'height endpoints')
        for y in (floorD,d-a):
            u=b+a+y-c
            pos(u-movement*p,'denominator')
            k0=base(z,y)
            tests.append(delta(k0+smallest*loss,u,0))
            for x in (smallest,Dmax):
                tests.append(delta(k0+x*theta,u,x/4-movement*p))
    need(len(tests)==13,'quadrilateral')
    if min(y.lo for y in tests)>0:
        return (tests[0],bmin(*tests[1::3]),bmin(*tests[2::3]),bmin(*tests[3::3]))

def cell(B,lo,hi,zmin,zmax):
    u,n,t=B['U'],B['n'],B['t']
    s0=tick((lo+hi)/2)
    qref=I('.46')
    y=at(u,n,t,Diff(s0,1,0),Diff(e*qref,0,1))
    F=graph(y,B['ip'])[1]
    H0=-F.h
    pos(H0,'positive slope')
    pos(I('3.06')-H0,'slope ceiling')
    q0=qref+(F.f+bmin(F.g*(lo-s0),F.g*(hi-s0)))/(e*H0)
    if q0.lo>zmax.hi:
        return ('tilt',(q0-zmax,))
    y0=at(u,n,t,Diff(lo,1,0),Diff(e*zmax,0,1))
    y1=at(u,n,t,Diff(hi,1,0),Diff(e*zmax,0,1))
    b0,g0=both(y0)
    b1,g1=both(y1)
    for o in (b0.g,-b0.h,-g1.g,-g1.h):pos(o,'corner derivative')
    b=upper(-b0.f)
    zh=upper(Da-g1.f)
    if zh.hi<zfloor.lo:
        return ('height',(zfloor-zh,))
    if b.hi<I('.0174').lo:
        return ('B',(I('.0174')-b,))
    need(b.hi<I('.04616').lo,'B upper')
    need(zh.hi<I('.014').lo,'height upper')
    correction=e*H0*bmax(0,zmax-q0)
    b2,g2=both(at(u,n,t,lo,e*zmin))
    b3,g3=both(at(u,n,t,hi,e*zmin))
    bn=-bmax(b0.f,b1.f,b2,b3)-correction/B['cb']
    zl=lower(bmax(zfloor,Da-bmax(g0.f,g1.f,g2,g3)-correction/B['cc']))
    if zl.lo>zh.hi:
        return ('height',(zl-zh,))
    if bn.lo>=I('.0304').hi and zh.hi<=I('.0061').lo:
        witness=third(b,zh)
        if witness:return ('third',witness)
    share=1-H0*B['B']*Dmax/B['cc']
    pos(share-I('.76'),'local share')
    pos(1-share,'local share upper')
    fixed=q0+share*bmax(0,zmin-q0)+lo*lam/e
    proof=comparison(B,lo,hi,zmax,b,zl,zh,B['cost']-fixed)
    if proof:return ('paid',proof)

def span(x,t0,t1):
    return t0+(t1-t0)*I(x)

def run_grid(B):
    from hashlib import sha256
    todo=[(Q(0),Q(1),Q(0),Q(1),0)]
    tally=collections.Counter()
    areas=collections.Counter()
    worst={}
    total=depth=0
    sig=sha256()
    while todo:
        l,h,x,y,d=todo.pop()
        if total%64==0:stop()
        total+=1
        depth=max(depth,d)
        item=cell(B,span(l,Ylo,Yhi),span(h,Ylo,Yhi),Qtop*I(x),Qtop*I(y))
        if item is None:
            need(d<55 and total<50000,('unresolved',str(l),str(h),str(x),str(y)))
            if (h-l)*1261>=(y-x)*1710:
                m=(l+h)/2
                todo.extend(((m,h,x,y,d+1),(l,m,x,y,d+1)))
            else:
                m=(x+y)/2
                todo.extend(((l,h,m,y,d+1),(l,h,x,m,d+1)))
            continue
        name,gaps=item
        for gap in gaps:pos(gap,'critical comparison')
        vals=[floor(t,10**30)for t in gaps]
        if name in worst:vals=[min(a0,a1) for a0,a1 in zip(worst[name],vals,strict=True)]
        worst[name]=vals
        tally[name]+=1
        areas[name]+=(h-l)*(y-x)
        sig.update(('%s %s %s %s %s\n'%(l,h,x,y,name)).encode('ascii'))
    need(sum(areas.values())==1 and total==2*sum(tally.values())-1,'closed coverage')
    need(tally['paid'] and tally['third'],'both decision branches')
    return dict(tried=total,depth=depth,closed=dict(tally),
                fraction={k:str(v)for k,v in areas.items()},digest=sig.hexdigest(),margin30=worst)

def main():
    need(sys.version_info>=(3,11) and sys.flags.isolated and sys.flags.no_site and
         sys.dont_write_bytecode,'Python environment')
    T=top()
    B,table=static(T)
    try:static(T,I('.006594'))
    except ValueError as ex:
        need(ex.args[0][:2]==('static',0),'adverse static')
    else:raise ValueError('static perturbation accepted')
    angles=shifted(B)
    count=sum(len(x)for x in table.values())
    print('STATIC PASS',count,angles['rectangles'],flush=True)
    stop()
    grid=run_grid(B)
    print(json.dumps(dict(status='PASS',negative=['.006594'],
            margins20=table,critical20=angles,grid=grid),separators=(',',':'),sort_keys=True))

if __name__=='__main__':main()
