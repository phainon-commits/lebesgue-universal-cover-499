"""Independent algebra for the new right-hand piecewise affine allowance.
Direct interval tests of R (19) and of the small-angle functions. No fitting
of the 26 supporting tangents or price-dependent choice of pose.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from review33geom import (iv as I,Q,Box,Diff,need,pos,sq,root,bmin,bmax,
    stop,tick,floor,ceil,ga,px,r,H,P,J,q,v,w,j,k,a,Da,D,L,N,M,sub,add,dot,det,e,p,eta)
X=1/(a+r/3)
Bmax=57*e
G=q[1]/r
S1=q[0]+q[1]/(2*r)
S0=(1-G)*a
A=add(N(a),q)
C=I('.751')
psi=I('.38925')
s0=I('.005')
z1=I('.99720')
z2=I('3.25')
h0=X*(r/3-a)
def Rknots(rows):
    need(len(rows)==27 and all(len(x)==5 and all(type(y)is int for y in x) for x in rows),'knots')
    knots=[(Q(x,10**6),Q(y,10**5))for x,y,*_ in rows]
    need(knots[0]==(0,0) and knots[-1]==(Q('.16'),Q('1.50824')) and
         all(b>x and c>y for (x,y),(b,c) in zip(knots,knots[1:])),'profile order')
    return knots

def left(pts):
    h=sub(N(a),(H,Da))
    y,v0,j0=-h[1],dot(h,v),dot(h,j)
    for check in (y,-v0,j0,j0-I('.16')*y*I('2.26'),
                  j0+I('.16')*(-v0-y/r)):
        pos(check,'left cone')
    b=I('.0304')
    corners=[]
    for angle,Z in (('.01395','.00063'),('.01395','.00265'),('.01780','.00265'),('.01780','.00610')):
        s,z=I(angle),I(Z)
        c=Da-z
        base=(b+eta-c)*s-I('.75015')*s*s
        U=(H+(c-2*b)/(2*r))*s-z+I('.36')*s*s
        pos((H+(c-2*I('.11078'))/(2*r))*s-z-I('1.347')*sq(s)-I('.000355'),'left backup')
        margin=min(floor(base+x*(y*U-v0*base)/j0-e*f) for x,f in pts)
        need(margin>0,'left cost')
        corners.append(margin)
    den=2*a-Da-3*Bmax
    pos(den-I('.061'),'ordinary denominator')
    pos(1-I('7.84')*(2*a-Da),'upper speed')
    upper=bmax(*(e*(z-I('.0115')*x/e+C*e/sq(den))/den for x,z in pts))
    pos(I('.00060')-upper,'upper angle')
    for s,z in pts:
        need(z<=57*s,'linear cap')
        pos(z1+z2*s-z,'backup cap')
        pos(1+I('3.1888')*(s-p)-z,'short cap')
    return dict(backup=corners,upper_angle=ceil(upper))

def Tangent(i,lo,hi):
    if i==0:
        return psi*e*(H+(2*lo-a)/(2*r))/(2*a-lo),I(0)
    if i in (1,2):
        return I(0),I(0)
    u=Diff(I('.08') if i==3 else I('.1431'),1)
    if i==5:
        t=a-D(u)
    else:
        z=H+(2*u-a)/(2*r)
        z0=psi*e*z/(2*a-u)
        t=psi*e*(z+z0/(2*r))/(2*a-u-2*z0)
    return t.f+(lo-u.f)*t.g,t.g

def ordinary(pts):
    data=[('.024','.056','5.20'),('-.109','.056','5.42'),('-.109','.159','7.84'),
          ('.056','.100','7.84'),('.100','.1431','7.84'),('.1431','.148','7.84')]
    count=0
    bounds=[]
    for i,triplet in enumerate(data):
        lo,hi,W=map(I,triplet)
        c,z=Tangent(i,lo,hi)
        need(min(c.lo,z.lo)>=0,'affine lower minorant')
        pos(I('.006')-c-(hi-lo)*z,'minorant height')
        if i==0:pos(2*e-c,'first interval')
        upper=Bmax if i==2 else 2*e if i==0 else s0
        if i<3:pos(W*(2*a-2*upper-I('.056'))-1,'slow speed')
        R=C*W*W
        U=I('2.62')-I('.38')*e*W*W
        pos(R-X*W*(H-(lo+a)/(2*r)),'tilt maximum')
        def three(d,upper_flag):
            d=Diff(d,1)
            m=c+z*(d-lo)
            bot=2*e if i==1 else s0 if i==2 else m
            B=upper if upper_flag else bot
            V=1-X*B-e*(sq(X)/2+R-X*W*(H-(d+a)/(2*r)))
            d0=2*a-2*m-d
            n=H+(d+a-m)/(2*r)
            g=H+(2*d-a+m)/(2*r)
            for it in (d0,n,g):
                pos(it.f,'positive factors')
            out=[]
            for x,y in pts:
                h=d0+n*x
                j0=(y-B*x/e+e*R)*d0
                out.extend((V*h-j0,W*(2*a-2*B-d)*h-j0,(U+m/e)*(2*a-B-m-d)*h-g*j0))
            return out
        current=[]
        for flag in (False,True):
            # Degree <= 3. Hermite data determine the Bernstein coefficients.
            l=three(lo,flag)
            h=three(hi,flag)
            for x,y in zip(l,h,strict=True):
                coeff=(x.f,x.f+x.g*(hi-lo)/3,y.f-y.g*(hi-lo)/3,y.f)
                for c0 in coeff:
                    pos(c0,'ordinary interpolation')
                    count+=1
                current.append(min(map(floor,coeff)))
        bounds.append(min(current))
        stop()
    need(count==3888,'ordinary coverage')
    return dict(checks=count,positive=bounds)

def contact(t,s):
    return A[1]+q[0]*t+q[1]*s-root(1-sq(A[0]+H-q[1]*t+q[0]*s))

def pack(lo,hi):
    return Box(lo.lo,hi.hi)

def adaptive(left,right,check):
    stack=[(left,right,0)]
    whole=right-left
    width=I(0)
    good=[]
    depth=0
    while stack:
        l,h,k0=stack.pop()
        mid=tick((l+h)/2)
        n=check(pack(l,h),mid)
        if n.lo<=0:
            need(k0<40 and l.hi<mid.lo<=mid.hi<h.lo,('uncovered interval',l,h,n))
            stack.extend(((mid,h,k0+1),(l,mid,k0+1)))
        else:
            width+=h-l
            good.append(floor(n,10**20))
            depth=max(depth,k0)
        if len(good)%256==0:stop()
    need(width.lo<=whole.lo<=whole.hi<=width.hi and len(good)>0,'interval sum')
    return dict(cells=len(good),depth=depth,gap20=min(good))

def transfer(pts):
    # Direct lower enclosure of (19), with C=B and all 27 maxima retained.
    def test(B,_):
        T=root(2*ga*B)-px*B
        g=contact(T,I(0))
        gap=2*a-2*B-g
        d=2*a-2*B-I('.056')
        ratio=(H+(g+a-B)/(2*r))/gap
        rates=[z-B*x/e for x,z in pts]
        val=bmax(*rates)
        q0=C*e/sq(d)
        err=q0*sq(bmin(1,val+q0))
        f=bmax(*((rate+err)/(1+ratio*row[0]) for rate,row in zip(rates,pts,strict=True)))
        h=h0+X*B-13*e
        so=S0+S1*g+G*B-T
        Z=G*gap+so
        if min(o.lo for o in (h,gap,d,ratio,Z))<=0:return I(-1)
        return (h*Z-f*bmax(0,-so))/gap-e*(I('.541')*sq(h)+I('.696')*sq(f))/sq(d)
    return adaptive(2*e,Bmax,test)

def small():
    # Lower bound Lambda+Pi directly from R (20) on the t-interval.
    den=2*a-4*e-I('.024')
    h=I('.39306')
    speed=h/den
    top=(1+60*e)/den
    for req in (I('4.501')-top, I('2.61')-(H+(I('.024')+a)/(2*r))/den,
                (1-2*p-I('14.3')*e)/(2*a+I('.030'))-X,
                1-2*p-I('14.3')*e-C*e*sq(I('4.52'))-57*I('.0117'),
                ga-2*e-px*I('.02025')-I('.452'),
                I('.0116')-p-e*(I('4.501')-X+X*sq(e*top)/2)*ga*(1+I('.16')*I('2.61'))/I('.452'),
                I('.00056')-e*sq(I('4.501')-X)/2-X*sq(e*top)*(e*top)/6,
                H+(a-2*e-I('.030'))/(2*r)-(2*a+I('.030'))/(2*r),
                60*e-2*p-C*e*sq(top)):
        pos(req,'small basic')
    def price(t,B,d):
        return h*(G+(S0+S1*d+G*B-t)/(2*a-2*B-d))-I('.541')*e*sq(speed)
    def cost(t,which):
        B=I(0) if which==0 else I('.74')*e
        d=contact(t,I(0))
        if which:d=contact(t,e*price(t,B,d))
        lam=(price(t,B,d)+sq(t+px*B)/(2*e))/ga
        if which:
            return lam+(H+(d+a-B)/(2*r))/(2*a-2*B-d)
        return lam
    def lower(t,m,which):
        U=cost(Diff(t,1),which)
        centered=cost(m,which)+U.g*(t-m)
        return bmax(U.f,centered)-(I('3.19718') if which else I('.74'))
    reports=[adaptive(I('.00020'),I('.02025'),lambda t,m:lower(t,m,i)) for i in (0,1)]
    d=contact(I('.00020'),I(0))
    c=I('.38925')*(H+(2*d-a)/(2*r))+H+(d+a-2*e)/(2*r)
    weak=c/(2*a-d)
    nu=I('2.61')
    penalty=(nu/2-a+2*e)*sq(top)*e/2
    for req in (weak-I('3.32'), (weak-penalty-nu*I('.00056'))/(1+p*nu)-I('3.30'),
                (I('3.19718')-penalty)/(1+p*nu)-I('3.1888'),
                (I('.0116')-p)*(I('3.30')-I('3.1888'))-I('.00056')):
        pos(req,'saturation')
    return reports

def low(pts,rows):
    need(len(rows)==13,'low regions')
    base=sub(L(Da),M(a))
    direction=J(P)
    hk,hj=dot(base,k),dot(base,direction)
    right=[]
    tilt=[]
    count=0
    for i,(cost,b,w0) in enumerate(rows):
        Z,B=I(cost)/10**6,I(b)/10**6
        pos(Bmax-B,'low b limit')
        t=hj+root(sq(hj)+2*Z*hk)
        d=a+px*t-root(2*ga*t-sq(ga*t))
        pos(I('.0112')-t,'t limit')
        pos(d-I('.0327'),'lower limit')
        pos(I('.08')-d,'upper limit')
        c=Da-I('.0005')
        bands=[(d,I('.08'),I('10.7' if i<12 else '2'),c,Da),
               (I('.08'),I('.122'),I(6),c,Da),
               (I('.122'),I('.126'),I(w0),c,Da)]
        if i==0:bands.append((I('.122'),a,I('3.60'),Da-I('.00231'),Da+I('.00067')))
        for l,h,W,c0,c1 in bands:
            count+=1
            penalty=C*e*sq(W)
            for value in (B,Bmax):
                for x,y in pts:
                    gap=W*(a-value+l-c1+(H+(c0+l)/(2*r))*x)+value*x/e-y-penalty
                    pos(gap,'low right price')
                    right.append(floor(gap))
                gap=1-X*Bmax-W*(a-value+h-c0)-penalty-e*sq(X)/2
                pos(gap,'low tilt')
                tilt.append(floor(gap))
        stop()
    need(count==40 and len(right)==2160 and len(tilt)==80,'low belt count')
    return dict(bands=count,checks=len(right)+len(tilt),right=min(right),tilt=min(tilt))

def verify(pts,belt):
    return dict(left=left(pts),ordinary=ordinary(pts),transfer=transfer(pts),
                small=small(),low=low(pts,belt))
