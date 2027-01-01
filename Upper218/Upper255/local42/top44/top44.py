"""Interval first variations on the upper chain for signed moving face profiles."""
from pathlib import Path
from itertools import product
from fractions import Fraction
import json
import sys

root=Path(__file__).resolve().parents[2]
base=root/'prec28'/'base'
if not base.is_dir():
    base=root/'cuts'/'precision'/'base'
sys.path.insert(0,str(base))
from vary_roots import region
from paired import X
from local import (O,I,iv,span,half,r,u,v,w,j,k,D,N,L,dot,det,rot,turn,mirror,
                   add,sub,mul,norm,sq,circle,var,h_of,top,require)

def neg(x):
    return mul(-1,x)

def sy(x):
    return (-x[0],x[1])

def rep(x):
    return [a.rep() for a in x]

def inside(x,lo,hi,why):
    require(iv(lo).h<x.l<=x.h<iv(hi).l,(why,x.rep(),lo,hi))

def zero(x):
    require(x.l<=0<=x.h,('identity incompatible',x.rep()))

def lo(*values):
    return I(min(t.l for t in values),min(t.h for t in values))

def hi(*values):
    return I(max(t.l for t in values),max(t.h for t in values))

def product3(L,z):
    return sum(a*b for a,b in zip(L,z,strict=True))

def Lrow(t,n,p):
    tu,tv,tw=t
    a,b=n[0]-n[1]/(2*r),n[1]/r
    z=(a*tu+b*tv-det(n,p))/(tv-tu-tw)
    return (a+z,b-z,z)

def Dprime(c):
    z=iv('.75')+r*c
    return half-r*z/(1-z*z).root()

def middle():
    a=span('.125310885334','.125310885335')
    reg=region(a,steps=4)
    b,c,_=reg['x']
    _,_,_,R,U,Q,T,_=top(h_of(a,b,c),b,c)
    n=sub(T,Q)
    m=N(b)
    d=D(c)
    M=(-half,d)
    p=circle(-2*a)
    q=turn(v,p)
    Z=mirror(U)
    C,F=Z[0],Z[1]-b-c
    phase=mul(2,(C,-F))
    zero(norm(phase)-1)
    # The stationary angle is interior to the second angular interval.
    inv=(phase[0],-phase[1])
    alpha=sub(Z,M)
    beta=turn((half,-r),sub(R,m))
    inside(det(alpha,inv),0,1,'stationary after alpha')
    inside(det(inv,beta),0,1,'stationary before beta')
    p1=sub(turn(phase,Z),u)
    p2=add(turn(phase,m),v)
    p3=turn(phase,L(c))
    tx=-half-p1[0]
    tr=(tx,(half-dot(v,p2)-tx/2)/r)
    pp=[add(point,tr) for point in (p1,p2,p3)]
    normals=(neg(u),v,neg(w))
    for h,point in zip(normals,pp):
        zero(dot(h,point)-half)
    # If reflected in the v-axis, the only surviving additional turn is +60 degrees.
    cloud=[add(turn(phase,P),tr) for P in (M,L(c),R,m,Z)]
    gaps=[]
    for hand in (0,1):
        t=u
        for code in range(6):
            moved=[turn(t,mirror(P) if hand else P) for P in cloud]
            gap=hi(*(dot(f,P)-half for P in moved for f in (p,neg(q))))
            if (hand,code) not in {(0,0),(1,1)}:
                inside(gap,'.01122','.2','strict stationary phase')
                gaps.append(gap)
            t=turn(v,t)
    assignments=(('u-','v+','w-'),('u+','w+','v-'))
    axes={'u':u,'v':v,'w':w}
    ranges={'u':(-a,r/3),'v':(-r/3,a),'w':(-D(a),r/3)}
    contacts=[]
    for hand,keys in enumerate(assignments):
        trows=[]
        for label,pt in zip(keys,pp,strict=True):
            z=sy(pt) if hand else pt
            axis=axes[label[0]]
            zero(dot(axis,z)-(half if label[1]=='+' else -half))
            coord=det(axis,z)
            low,high=ranges[label[0]]
            require(coord.l>low.h and coord.h<high.l,'critical contact outside segment')
            trows.append((label,coord))
        contacts.append(trows)
    b1=var(b,0)
    c1=var(c,1)
    x=X(b1,c1)
    y=X(-b1,D(c1))
    z=mirror(y)
    H=half*half-sq(z[0])-sq(z[1]-b1-c1)
    zero(H.v)
    Xn=dot(n,x)
    Yn=dot(n,y)
    ax=Xn.d[1]
    by=-Yn.d[1]
    slope=-Xn.d[0]/ax
    eta=-Yn.d[0]+by*slope
    running=H.d[0]+H.d[1]*slope
    lam=eta/running
    ratio=(by-lam*H.d[1])/ax
    for name,num,left,right in [
        ('ax',ax,'.12538','.12539'),('by',by,'.05981','.05982'),
        ('slope',slope,'-.03523','-.03522'),('eta',eta,'.04086','.04087'),
        ('H_s',running,'.11129','.11130'),('H_c',H.d[1],'.16230','.16231'),
        ('lambda',lam,'.3671576','.3671577'),('ratio',ratio,'.0018141','.0018142')]:
        inside(num,left,right,name)
    h=norm(sub(T,R)).root()
    g=norm(sub(U,R)).root()
    zero(dot(n,sub(U,R)))
    require(dot(sub(R,T),sub(U,R)).l>0,'chord orientation')
    bt=dot(T,j)-(1-sq(half+dot(T,v))).root()
    nx=(d,b,-c)
    ny=(c,-b,-d)
    I0=X(a,a)
    P=add(N(a),v)
    Pl=add(L(D(a)),w)
    M1=neg(rot(sub(I0,P)))
    M2=neg(rot(sub(T,I0)))
    static=dict(a=a,b=b,c=c,h=h,g=g,ax=ax,by=by,slope=slope,Hb=H.d[0],Hc=H.d[1],
                Hrun=running,eta=eta,lam=lam,ratio=ratio,rawratio=by/ax,
                tightest_stationary_cut=lo(*gaps),Dprime=Dprime(a),
                endspeed=-Dprime(a)*(1-dot(sub(X(-bt,D(a)),L(D(a))),w)))
    rows={'X_R':Lrow(nx,n,R),'Y_U':Lrow(ny,n,U)}
    return dict(a=a,b=b,c=c,d=d,R=R,U=U,T=T,n=n,p=p,q=q,bt=bt,P=P,Pl=Pl,
                M1=M1,M2=M2,h=h,g=g,lam=lam,ratio=ratio,contacts=contacts,
                rows=rows,static=static,reg=reg)

def A_geometry(S,d):
    """One signed A trial. Both complete arcs are present."""
    a,p,q,R,T,n=(S[k] for k in ('a','p','q','R','T','n'))
    M1,M2=S['M1'],S['M2']
    source=(d,a,-a)
    # A0 and A5 projections at zero. The two unit arcs follow by normalized chords.
    pts=[(half,d),N(a),add(N(a),v),add(N(a),q),X(a,a)]
    pts+=list(map(sy,pts))
    unit={(0,5),(1,2),(1,3),(6,7),(6,8),(1,4),(1,9),(4,6),(6,9)}
    for i,x in enumerate(pts):
        for l,z in enumerate(pts[:i]):
            margin=1-norm(sub(x,z))
            if (l,i) in unit:
                zero(margin)
            else:
                require(margin.l>0,('A diameter',l,i,margin))
    ns=(neg(u),v,neg(w))
    grid=[iv(x) for x in ['0','.10','.182','.268']]
    signs=[]
    for ix,indices in enumerate([(5,2,6),(5,4,6),(1,4,6)]):
        base=sum(dot(m,pts[i]) for m,i in zip(ns,indices))
        slope=sum(det(m,pts[i]) for m,i in zip(ns,indices))
        require((base+3*half).l>0,'A quadratic not concave')
        if not ix:
            zero(base-3*half)
            require(slope.l>0,'A opening')
        for t in grid[ix:ix+2]:
            if t.h:
                signs.append(base-3*half+2*slope*t-(base+3*half)*sq(t))
    signs.extend([dot(turn(v,q),pts[9])-half,dot(neg(p),pts[8])-half])
    require(lo(*signs).l>0,'A phase gates')
    area=tuple(x+y for x,y in zip(Lrow(source,M1,N(a)),Lrow(source,M2,L(a))))
    return dict(source=source,wrong=(a,-a,-d),area=area,at_T=Lrow(source,n,T),
                drift=-dot(M1,j)-dot(M2,k),drift_T=-dot(n,k),
                A0=Lrow(source,neg(q),N(a)),A5=Lrow((a,-a,-d),p,add((-half,a),p)),
                angle_cut_margin=lo(*signs))

def arm(t,x,y):
    n=sub(x,N(t))
    m=sub(x,y)
    delta=det(n,m)
    require(delta.l>0,'left branch')
    return m,dot(n,j)/delta,dot(m,k)

def chart(S,s,tail,clip=True):
    a,R,T,n,bt=(S[v] for v in ('a','R','T','n','bt'))
    if tail:
        b=bt+s*(a-bt)
        c=a
        x=X(b,c)
    else:
        x=add(R,mul(s,sub(T,R)))
        b=dot(j,x)-(1-sq(half+dot(v,x))).root()
        c=dot(k,x)-(1-sq(half+dot(w,x))).root()
    d=D(c)
    y=X(-b,d)
    xm,bx,kx=arm(b,x,L(c))
    ym,by,ky=arm(-b,y,L(d))
    if tail:
        # ky >= 0 at the endpoint follows from ARC_TRADE, not a rounded zero test.
        if clip:
            ky=I(max(0,ky.l),ky.h)
        nx=xm
        ny=ym
        sx=bx*(a-bt)
        sy0=by*(a-bt)
        ax=kx
        ay=-Dprime(c)*ky
    else:
        nx=n
        sx=S['h']
        et=sub(T,R)
        bp=dot(sub(x,N(b)),et)/dot(sub(x,N(b)),j)
        cp=dot(xm,et)/kx
        yc=mul(Dprime(c)*ky/det(sub(y,N(-b)),ym),rot(sub(y,N(-b))))
        yp=add(mul(by*bp,rot(ym)),mul(cp,yc))
        sy0=norm(yp).root()
        ny=mul(-1/sy0,rot(yp))
        ax=kx*det(sub(x,N(b)),nx)/det(sub(x,N(b)),xm)
        ay=-dot(yc,ny)
        require(bp.l>0,'rt parameter sign')
    require(sx.l>0 and sy0.l>0 and ax.l>0 and (ay.l>=0 or (tail and not clip)),'nonpositive chart factor')
    rho=(-Dprime(c)*by*ky)/(bx*kx)
    require((rho.l>=0 or (tail and not clip)) and rho.h<iv(1).l,'density ordering')
    zero(ay*sy0-rho*ax*sx)
    require((b+c-d).l>iv('.019').h,'three-anchor determinant')
    tx=(d,b,-c)
    ty=(c,-b,-d)
    t2=(d,c,-b)
    out=dict(x=x,y=y,sx=sx,sy=sy0,nx=nx,ny=ny,ax=ax,ay=ay,rho=rho,tx=tx,ty=ty,
             Lx=Lrow(tx,nx,x),Ly=Lrow(ty,ny,y))
    if tail:
        out.update(t2=t2,Lx2=Lrow(t2,sy(nx),sy(x)),Le2=Lrow(t2,neg(S['q']),N(a)))
    return out

def mesh(S,size):
    front=[]
    tail=[]
    ct=O
    cr=S['g']/2
    cu=cr
    h=S['h']
    theta=h/(h+S['g'])
    ratio=S['ratio']
    for i in range(size):
        s=span(Fraction(i,size),Fraction(i+1,size))
        f=chart(S,s,False)
        front.append(f)
        tail.append(chart(S,s,True))
        cost=h*(1-f['rho'])/size
        ct=ct+cost*s
        cr=cr+cost*(1-s)
    require((cr-ratio*cu).l>0,'stationarity minimizer')
    ww=(cr-ratio*cu)/(1+theta*ratio)
    wt=ct+(1-theta)*ww
    wu=cu+theta*ww
    require(wt.l>0 and wu.l>0,'nonpositive endpoint weights')
    return dict(front=front,tail=tail,wt=wt,wu=wu,size=size)

def box(profile,t):
    return tuple((-profile(k+'-',x),profile(k+'+',x)) for k,x in zip('uvw',t))

def box_min(values,Z):
    return sum(lo(a*l,a*h) for a,(l,h) in zip(values,Z,strict=True))

def evaluate(S,M,P,d=iv('.02227'),mix=iv(1)):
    """Return an interval enclosing the conservative bound for a profile oracle.
    P(label,t) returns an interval enclosing its exact value over t.
    A0 cut is relaxed to the whole anchor box. mix in [0,1] is the mirrored motion weight.
    """
    require(mix.l>=0 and mix.h<=iv(1).h,'bad blend')
    a=S['a']
    force=A_geometry(S,d)
    gamma=-S['p'][1]
    central=hi(*(sum(P(tag,t) for tag,t in row) for row in S['contacts']))
    zx=box(P,(S['d'],S['b'],-S['c']))
    zy=box(P,(S['c'],-S['b'],-S['d']))
    B=(box_min(S['rows']['Y_U'],zy)+S['ratio']*box_min(S['rows']['X_R'],zx)
       -S['lam']*central)
    ell=(P('C',-a)-box_min(force['A5'],box(P,force['wrong'])))/gamma
    head=M['wu']*B
    # With full mirror compensation the probe drift is shared by both
    # branches and integrates to the exact circular endpoint expression.
    if mix.l==mix.h==iv(1).h:
        head=head+ell*S['static']['endspeed']
        tail_ell=O
    else:
        tail_ell=ell
    size=M['size']
    for f in M['front']:
        h=box_min(f['Lx'],box(P,f['tx']))
        y=box_min(f['Ly'],box(P,f['ty']))
        head=head+(f['sx']*f['rho']*h+f['sy']*y)/size
    corners=list(product(*box(P,force['source'])))
    sums=[head+product3(force['area'],z)+ell*force['drift']
          +M['wt']*(product3(force['at_T'],z)+ell*force['drift_T']) for z in corners]
    for f in M['tail']:
        h=box_min(f['Lx'],box(P,f['tx']))
        y=box_min(f['Ly'],box(P,f['ty']))
        vmin=box(P,f['t2'])
        unit=f['ay']/f['ax']
        # For the second X phase, take a convex combination before minimizing.
        combo=tuple(mix*unit*Lx+(1-mix)*f['ay']/gamma*Le
                    for Lx,Le in zip(f['Lx2'],f['Le2']))
        revmin=box_min(combo,vmin)
        term=(1-mix)*f['ay']/gamma*P('E',a)-revmin
        nr=sy(f['nx'])
        f0=Lrow(force['source'],f['nx'],L(a))
        f1=Lrow(force['source'],nr,N(a))
        for i,z in enumerate(corners):
            h0=product3(f0,z)-tail_ell*f['ax']
            h1=product3(f1,z)-tail_ell*f['ax']
            cost=hi(unit*(h0-h),mix*unit*h1+term)
            sums[i]=sums[i]+f['sy']*(y-cost)/size
    return lo(*sums)

def verify(size=256):
    S=middle()
    M=mesh(S,size)
    a=S['a']
    rows={}
    for d in ['.02227','.1']:
        A=A_geometry(S,iv(d))
        rows[d]={k:rep(v) if type(v) is tuple else v.rep() for k,v in A.items()}
        rows[d]['with_T']=rep([x+M['wt']*y for x,y in zip(A['area'],A['at_T'])])
        rows[d]['drift_with_T']=(A['drift']+M['wt']*A['drift_T']).rep()
    # A common rotation and translation must survive the elimination exactly.
    normals={'u+':u,'u-':neg(u),'v+':v,'v-':neg(v),'w+':w,'w-':neg(w),
             'C':S['p'],'E':neg(S['q'])}
    V0=(iv('.2'),iv('-.13'))
    angle=iv('.17')
    def rigid(key,t):
        return dot(normals[key],V0)+(-1 if key.endswith('-') else 1)*(-t*angle)
    exact=dot(neg(rot(sub(S['Pl'],S['P']))),V0)+angle*(norm(S['P'])-norm(S['Pl']))/2
    rigidity={}
    for mv in ('0','.5','1'):
        check=evaluate(S,M,rigid,mix=iv(mv))
        zero(check-exact)
        rigidity[mv]=check.rep()
    zero(evaluate(S,M,lambda tag,t:O))
    derivative=S['reg']['slopes']
    n=S['n']
    B=var(S['b'],0); C=var(S['c'],1)
    def slope(point):
        val=dot(n,point)
        return val.d[0]*derivative[0]+val.d[1]*derivative[1]
    dR=slope(X(B,C))
    dU=slope(X(-B,D(C)))
    zero(dU+S['ratio']*dR)
    zero((S['g']+S['h'])*dR-S['g']*dot(n,k)-S['h']*dU)
    def sync(key,t):
        return t*(-S['p'][1])/a if key in ('C','E') else O
    A=A_geometry(S,iv('.02227'))
    expected=dot(n,k)*M['wt']-A['drift']-S['static']['endspeed']
    syn=evaluate(S,M,sync)
    zero(syn-expected)
    c_cost=expected/(-S['p'][1])
    inside(c_cost,'.0346','.0349','C endpoint coefficient')
    only_c=evaluate(S,M,lambda key,t:iv(int(key=='C')))
    only_e=evaluate(S,M,lambda key,t:iv(int(key=='E')))
    zero(only_c+c_cost)
    require(only_e.l==only_e.h==0,'mirror compensation still charged E')
    widths={}
    for key in ('u+','u-','v+','v-','w+','w-'):
        widths[key]=(-evaluate(S,M,lambda k,t:iv(int(k==key)))).rep()
    return dict(checks='PASS',pieces_per_arc=size,
                constants={k:v.rep() for k,v in S['static'].items()},
                central_rows={k:rep(v) for k,v in S['rows'].items()},
                contacts=[[(name,j.rep()) for name,j in group] for group in S['contacts']],
                A=rows,weight_T=M['wt'].rep(),weight_U=M['wu'].rep(),
                weight_Xi=(S['lam']*M['wu']).rep(),
                rho_RT=hi(*(f['rho'] for f in M['front'])).rep(),
                rho_IT=hi(*(f['rho'] for f in M['tail'])).rep(),
                rigid_exact=exact.rep(),rigid_enclosure=rigidity,
                sync_reference=expected.rep(),sync_enclosure=syn.rep(),
                C_cost=c_cost.rep(),E_cost=(-only_e).rep(),constant_face_costs=widths,
                direct_chord_speeds=[dR.rep(),dU.rep()])

if __name__=='__main__':
    print(json.dumps(verify(),indent=2))
