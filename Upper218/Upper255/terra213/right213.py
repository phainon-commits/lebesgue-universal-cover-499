"""Finite real-support certificate for a replacement P in RIGHT255V.
Only the standard library is needed. No search or geometric data files.
"""
from fractions import Fraction as Q
from math import isqrt
import json

# x/10^6, P/10^5, k/10^5, u/10^5; the last two columns are tangent parameters.
DATA = (
    (0,           0,    0,     0),
    (8105,    46198, 8773, 16290),
    (10526,   53277, 8110, 15806),
    (11000,   54654, 8010, 15732),
    (12000,   57401, 7816, 15585),
    (13200,   60416, 7607, 15425),
    (14400,   63285, 7423, 15283),
    (15500,   65804, 7273, 15166),
    (16000,   66879, 7209, 15115),
    (20000,   75199, 6786, 14776),
    (21200,   77573, 6683, 14692),
    (22500,   80023, 6580, 14607),
    (23700,   82224, 6491, 14533),
    (25000,   84548, 6402, 14459),
    (26000,   86297, 6338, 14405),
    (27000,   87947, 6275, 14353),
    (43000,  112331, 5597, 13764),
    (43900,  113593, 5570, 13740),
    (44100,  113785, 5563, 13734),
    (48700,  115330, 5370, 13560),
    (160000, 150824, 5000, 13210),
)

# RIGHT255V §8 (z, b0, W_+).
BELT = (
    (250, 4737,"3.60"), (274, 4837,"3.45"), (302, 5657,"3.00"),
    (330, 6487,"2.60"), (358, 7317,"2.30"), (374, 8197,"2.05"),
    (389, 9087,"1.82"), (410, 9957,"1.60"), (425,10857,"1.40"),
    (440,11757,"1.10"), (455,12667,".8"), (480,13537,".55"), (500,14490,".2"),
)

E = Q(255, 10**6)
SCALE = 10**42


def need(test, reason):
    if not test:
        raise ValueError(reason)


class I:
    """Closed rational intervals with denominator SCALE, rounded outwards."""
    __slots__ = ('l', 'h')

    def __init__(self, value, high=None):
        if high is not None:
            need(type(value) is type(high) is int and value <= high, "raw interval")
            self.l, self.h = value, high
        else:
            need(type(value) in (str, int, Q), "interval input")
            u = Q(value)*SCALE
            self.l, self.h = int(u//1), -int(-u//1)

    def __neg__(self):
        return I(-self.h, -self.l)

    def __add__(self, other):
        y = iv(other)
        return I(self.l + y.l, self.h + y.h)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-iv(other))

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        y = iv(other)
        p = (self.l*y.l, self.l*y.h, self.h*y.l, self.h*y.h)
        return I(min(p)//SCALE, -((-max(p))//SCALE))

    __rmul__ = __mul__

    def __truediv__(self, other):
        y = iv(other)
        need(y.l > 0, "positive denominator")
        return self*I(SCALE**2//y.h, -((-SCALE**2)//y.l))

    def __rtruediv__(self, other):
        return iv(other)/self

    def sqrt(self):
        need(self.l >= 0, "square root")
        return I(isqrt(self.l*SCALE), isqrt(self.h*SCALE)+1)


def iv(t):
    return t if type(t) is I else I(t)


def sq(t):
    return t*t


def gt(x, y, why):
    need(iv(x).l > iv(y).h, why)


def floor(t):
    return (t.l*10**15)//SCALE if type(t) is I else int((Q(t)*10**15)//1)


def nodes(data=DATA):
    need(len(data) >= 2 and all(len(row)==4 and all(type(v) is int for v in row)
                                 for row in data), 'integer knots')
    z = [(Q(x,10**6), Q(y,10**5), Q(k,10**5), Q(u,10**5)) for x,y,k,u in data]
    need(z[0]==(0,0,0,0) and z[-1][0]==Q(4,25), 'domain')
    need(all(a[0]<b[0] and a[1]<b[1] for a,b in zip(z,z[1:])), 'order')
    return z


a = I(I(".125310885334").l, I(".125310885335").h)
r = I(".75").sqrt()
e = I(E)
chi = 1/(a+r/3)
eps = chi*e
px = (1-4*sq(a))/(1+4*sq(a))
ga = 4*a/(1+4*sq(a))
qx = px/2+r*ga
qy = r*px-ga/2
ax = qx-I(".25")-r*a
ay = qy-r/2+a/2
S = qx+qy/(2*r)
G = qy/r
C0 = (1-G)*a
reach = 57*e
half = I(".5")


def D(d):
    return (d-r)/2+(1-sq(I(".75")+r*d)).sqrt()


def common(z):
    # LEFT255V §§1, 3, 4.2, 4.3. Check each of the six exact prices.
    lines = [(Q(c),Q(m)) for c,m in (("0","57"),(".225","29.24"),(".336","20.80"),
             (".227","29.05"),(".468","15.24"),(".99720","3.25"))]
    margins = [c+m*x-y for x,y,*_ in z[1:] for c,m in lines]
    need(min(margins)>=0, 'left cap')
    gt(z[1][0],I("10.7")*e,'first positive knot')
    gt(I(".16"),I(".157")/(1-sq(I(".157"))).sqrt(),'regular domain')
    # RIGHT255V §5 rightmost case and §7 short part.
    den = 2*a-D(a)-3*reach
    gt(den,'.061','large den')
    gt(1,I("7.84")*(2*a-D(a)),'large angle comparison')
    angle = max((e*(I(y)-I(".0115")*x/e+I(".751")*e/sq(den))/den).h for x,y,*_ in z)
    gt(".00060",I(angle,angle),'large angle')
    gt(1-2*eps-I("14.3")*e-I(".751")*e*sq(I("4.52")),57*I(".0117"),'short price')
    gt(I(".0117"),I(".0116")/(1-sq(I(".0116"))).sqrt(),'short endpoint')
    # Seven-point comparison; this check is not used as a sufficient condition.
    seven = [1+I("3.20468")*(x-eps)-y for x,y,*_ in z]
    gt(min(seven,key=lambda h:h.l),0,'seven')
    return dict(left_checks=len(margins), left_min=floor(min(margins)),
                seven_min=min(map(floor,seven)),large_angle_upper=-floor(I(-angle,-angle)))


def transfer(z):
    # Appendix A.2--A.3, with a fresh pair (k,u) at each nonzero endpoint.
    # The minimum of every quadratic is taken on the whole real line.
    L=Q("28.2")*E
    margins=[]
    for x,y,k,u in z[1:]:
        need(0<k<1 and 0<u<1 and x>Q(".16")*L,'tangent domain')
        m=(1-u*u)/(2*u)
        need(m*Q(".527852")>Q(".849337"),'tangent direction')

        def linear(B):
            t=k/2+(Q(".471621")/k-Q(".881801"))*B
            d=Q(".157495")-u-Q(".009187")*m+(Q(".849336")-Q(".527853")*m)*t
            Z=Q(".048932")+Q(".544581")*d+Q(".609511")*(Q(".250621")-B)-t
            O=t-Q(".048932")-Q("1.154092")*d-Q(".609511")*B
            return t,d,Z,O

        for B in (0,Q(".0153")):
            t,d,_,O=linear(B)
            need(t>0 and d<0 and O>0,'tangent signs')

        def evalpoly(B):
            _,_,Z,O=linear(B)
            h=Q(".394612")+Q("2.415540")*B-13*E
            F=(y+L*L-B*x/E)/(1+Q("1.5")*x-Q("1.24")*L)
            return h*Z-F*O-Q("12.5")*E*(Q(".541")*Q(".432")**2+Q(".696")*F**2)

        v,l,r0=evalpoly(0),evalpoly(-1),evalpoly(1)
        A=(l+r0)/2-v
        B=(r0-l)/2
        need(A>0,'quadratic convexity')
        margins.append(v-B*B/(4*A))
    need(min(margins)>Q(".0001"),'transfer')
    return dict(checked=len(margins),least=floor(min(margins)),all=list(map(floor,margins)))


def ordinary(z):
    # RIGHT255V §5, formula (18); verify all three inequalities for all knots.
    groups=((".024",".056","5.20"),("-.109",".056","5.42"),("-.109",".159","7.84"),
            (".056",".100","7.84"),(".100",".1431","7.84"),(".1431",".148","7.84"))
    results=[]
    eh=e*I(".38925")
    for i,(l,h,W) in enumerate(groups):
        l,h,W=I(l),I(h),I(W)
        M=A=I(0)
        if i==0:
            M=eh*(half+(2*l-a)/(2*r))/(2*a-l)
            gt(2*e,M,'M0')
        elif i in (3,4):
            t=I(".08") if i==3 else h
            K=half+(2*t-a)/(2*r)
            D0=2*a-t
            P=eh*K/D0
            T=eh*(K+P/(2*r))/(D0-2*P)
            P1=(eh/r+P)/D0
            A=(eh*(1+P1/2)/r+T*(1+2*P1))/(D0-2*P)
            M=T+(l-t)*A
        elif i==5:
            M=a-D(l)
            A=r*(I(".75")+r*l)/(1-sq(I(".75")+r*l)).sqrt()-half
        need(M.l>=0 and A.l>=0,'ordinary tangent sign')
        gt(".006",M+A*(h-l),'ordinary tangent end')
        RR=I(".751")*sq(W)

        def at(d):
            m=M+A*(d-l)
            U=I("2.62")-I(".38")*e*sq(W)+m/e
            V=1-e*(sq(chi)/2+RR-chi*W*(half-(d+a)/(2*r)))
            D0=2*a-d-2*m
            k=half+(2*d-a+m)/(2*r)
            N=half+(d+a-m)/(2*r)
            need(min(D0.l,k.l,N.l)>0,'ordinary signs')
            first=(2*e if i==1 else I(".005") if i==2 else m)
            last=(2*e if i==0 else reach if i==2 else I(".005"))
            values=[]
            for B in (first,last):
                for x,y,*_ in z:
                    H=D0+N*x
                    L=(I(y)-B*x/e+e*RR)*D0
                    values.append(((V-chi*B)*H-L,W*(2*a-2*B-d)*H-L,
                                   U*(2*a-B-m-d)*H-k*L))
            return values

        actual=[at(d) for d in (l,(2*l+h)/3,(l+2*h)/3,h)]
        mins=[SCALE]*3
        for row in zip(*actual,strict=True):
            for j,(v,b,c,d) in enumerate(zip(*row,strict=True)):
                coeffs=(v,(18*b-9*c-5*v+2*d)/6,(18*c-9*b-5*d+2*v)/6,d)
                mins[j]=min(mins[j],*(p.l for p in coeffs))
        need(min(mins)>0,'ordinary')
        results.append([floor(I(m,m)) for m in mins])
    return dict(checked=6*2*len(z)*3*4,least_by_group=results)


def low(z):
    # RIGHT255V §8. (24) in all 39 + 1 cases.
    Da=D(a)
    hk=(I(".75")+r*Da)*r+(-r/2+Da/2-a)/2
    hj=(I(".75")+r*Da)*ga+(-r/2+Da/2-a)*px
    right=[]
    tilt=[]
    for i,(cost,b,w) in enumerate(BELT):
        Z,B=I(cost)/10**6,I(b)/10**6
        t=hj+(sq(hj)+2*Z*hk).sqrt()
        d=a+px*t-(2*ga*t-sq(ga*t)).sqrt()
        parts=[(d,I(".08"),I("10.7" if i<12 else "2"),Da-I(".0005"),Da),
               (I(".08"),I(".122"),I(6),Da-I(".0005"),Da),
               (I(".122"),I(".126"),I(w),Da-I(".0005"),Da)]
        if i==0:
            parts.append((I(".122"),a,I("3.60"),Da-I(".00231"),Da+I(".00067")))
        for l,h,W,c0,c1 in parts:
            N=half+(l+c0)/(2*r)
            cost=I(".751")*e*sq(W)
            for x,y,*_ in z:
                b_=B if x else reach
                right.append(W*(a-b_+l-c1+N*x)+b_*x/e-y-cost)
            tilt.append(1-chi*reach-W*(a-B+h-c0)-cost-e*sq(chi)/2)
    for name, vals in (("belt",right),("belt tilt",tilt)):
        gt(min(vals,key=lambda v:v.l),0,name)
    return dict(checked=len(right)+len(tilt),right=min(map(floor,right)),tilt=min(map(floor,tilt)))


def small(z):
    # RIGHT255V §7, with the common residual kept until the last comparison.
    beta=I(".39306")
    D0=2*a-4*e-I(".024")
    Wb=beta/D0
    W=(1+60*e)/D0
    gt("4.501",W,"speed")
    gt((1-2*eps-I("14.3")*e)/(2*a+I(".030")),chi,"tilt orientation")
    gt(ga-2*e-px*I(".02025"),".452","q weight")
    gt(I(".0116")-eps,(I("4.501")-chi+sq(e*I("4.501"))*chi/2)*e*ga*
       (1+I(".16")*I("2.61"))/I(".452"),"residual")
    gt(".00056",e*sq(I("4.501")-chi)/2+chi*(e*W)*sq(e*W)/6,"residual fallback")
    gt(I(".5")+(a-2*e-I(".030"))/(2*r),(2*a+I(".030"))/(2*r),"motion signs")
    gt(".452",(e*W)/r,"cone")

    def f(t,s,ds):
        k=ax+half-qy*t+qx*s
        root=(1-sq(k)).sqrt()
        return ay+qx*t+qy*s-root,qx+qy*ds+k*(-qy+qx*ds)/root

    def room(B,t,d,dp):
        den=2*a-2*B-d
        o=C0+S*d+G*B-t
        return (beta*(G+o/den)-I(".541")*e*sq(Wb),
                beta*((S*dp-1)*den+o*dp)/sq(den))

    def lam(B,t,d,dp):
        R,Rp=room(B,t,d,dp)
        return ((sq(t+px*B)/(2*e)+R)/ga,((t+px*B)/e+Rp)/ga)

    zero=I(0)
    u=I("8.5")*e
    L,Lp=lam(zero,u,*f(u,zero,zero))
    seed=L-ga*e*sq(Lp)/2
    gt(seed,".74","seed")
    b=I(".74")*e
    t=I(".00543")
    R,Rp=room(b,t,*f(t,zero,zero))
    d,dp=f(t,e*R,e*Rp)
    L,Lp=lam(b,t,d,dp)
    Pi=(half+(d+a-b)/(2*r))/(2*a-2*b-d)
    Pip=dp*(Pi+half/r)/(2*a-2*b-d)
    alpha=L+Pi-ga*e*sq(Lp+Pip)/2
    gt(alpha,"3.19718","joint tangent")
    nmax=I("2.61")
    gt(nmax,(half+(I(".024")+a)/(2*r))/D0,"common ratio")
    loss=(nmax/2-a+2*e)*e*sq(W)/2
    m=(alpha-loss)/(1+eps*nmax)
    gt(m,"3.1888","saturation")
    d0=f(I(".00020"),zero,zero)[0]
    la=I(".38925")*(half+(2*d0-a)/(2*r))/(2*a-d0)
    ratio=(half+(d0+a-2*e)/(2*r))/(2*a-d0)
    gt(la+ratio,"3.32","other end tangent")
    far=(la+ratio-loss-nmax*I(".00056"))/(1+eps*nmax)
    gt(far,"3.30","other end")
    gt((I("3.30")-I("3.1888"))*(I(".0116")-eps),".00056","other cost")
    gt(60*e-2*eps-I(".751")*e*sq(W),0,"upper end")
    gt(la+ratio,alpha,"upper end fallback")
    gaps=[1+I("3.1888")*(x-eps)-y for x,y,*_ in z]
    gt(min(gaps,key=lambda v:v.l),0,'small')
    return dict(seed=floor(seed),joint=floor(alpha),saturation=floor(m),other=floor(far),
                gap=min(map(floor,gaps)))


def controls(z):
    def change(j,y):
        return [((v[0],Q(y),v[2],v[3]) if i==j else v) for i,v in enumerate(z)]
    def wrong(row,col,val):
        data=[list(v) for v in DATA]
        data[row][col]=val
        return data
    bad=[
        ('integer knots',lambda:nodes(wrong(1,3,True))),
        ('domain',lambda:nodes(wrong(-1,0,159000))),
        ('order',lambda:nodes(wrong(5,0,10000))),
        ('left cap',lambda:common(change(1,".462"))),
        ('seven',lambda:common(change(len(z)-1,"1.5172"))),
        ('ordinary',lambda:ordinary(change(18,"1.138"))),
        ('tangent signs',lambda:transfer(nodes(wrong(-1,2,1200)))),
        ('transfer',lambda:transfer(change(5,".605"))),
        ('small',lambda:small(change(len(z)-1,"1.509"))),
        ('belt',lambda:low(change(1,".470"))),
    ]
    results=[]
    for reason,test in bad:
        try:
            test()
        except ValueError as exc:
            need(str(exc)==reason,('unexpected failure',reason,str(exc)))
            results.append(reason)
        else:
            raise ValueError(('not rejected',reason))
    return results


def verify():
    z=nodes()
    return dict(status="PASS",step=255,den=10**15,nodes=len(z),
                common=common(z),ordinary=ordinary(z),transfer=transfer(z),
                small=small(z),belt=low(z),rejected=controls(z))


if __name__=="__main__":
    print(json.dumps(verify(),indent=2))
