"""Exact right-profile improvements from sharper transfer and left endpoint bounds."""
from pathlib import Path
import json
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import right213 as old
from right213 import (I,Q,E,need,gt,sq,floor,e,r,a,eps,D,reach)

# x/10^6, y/10^5, k/10^5, u/10^5, strip anchor/10^6
DATA=(
    (0, 0, 0, 0, 0),
    (8220, 46854, 8776, 16292, 8166),
    (10500, 53622, 8161, 15844, 7061),
    (11000, 55101, 8051, 15762, 6872),
    (12000, 57736, 7854, 15614, 6539),
    (13500, 61521, 7597, 15418, 6119),
    (15000, 65085, 7376, 15246, 5767),
    (16500, 68466, 7186, 15098, 5475),
    (18000, 71693, 7020, 14965, 5224),
    (19500, 74786, 6873, 14846, 5007),
    (21000, 77762, 6739, 14737, 4814),
    (22500, 80637, 6619, 14640, 4645),
    (24000, 83421, 6511, 14550, 4494),
    (25500, 86125, 6411, 14467, 4358),
    (27000, 88754, 6316, 14387, 4230),
    (29000, 92156, 6205, 14293, 4082),
    (31000, 95455, 6101, 14204, 3946),
    (33000, 98658, 6009, 14125, 3827),
    (35000, 101778, 5925, 14052, 3721),
    (37000, 104823, 5847, 13984, 3624),
    (39000, 107800, 5774, 13921, 3535),
    (41000, 110715, 5708, 13862, 3454),
    (42700, 113147, 5654, 13815, 3390),
    (43000, 113417, 5645, 13807, 3379),
    (44100, 113785, 5563, 13734, 3340),
    (48700, 115330, 5370, 13560, 3192),
    (160000, 150824, 5000, 13210, 2650),
)
BANDS=((".01395",".00063",".22568","29.579"),(".01395",".00265",".33619","21.37"),
       (".01780",".00265",".22737","30.029"),(".01780",".00610",".46820","16.072"))


def nodes(data=DATA):
    need(all(len(row)==5 and type(row[4]) is int for row in data),'strips')
    return old.nodes([row[:4] for row in data])


def left():
    Da=D(a)
    eta=a+I("2.62")*e
    b=I(".0304")
    Hx=-I(".75")-r*a
    Hy=-r/2+a/2-Da
    j=-r*Hx+Hy/2
    v=Hx/2+r*Hy
    gt(j,0,'orientation')
    gt(-v,0,'orientation')
    gt(-Hy,0,'orientation')
    out=[]
    for S,z,h,k in BANDS:
        S,z=I(S),I(z)
        c=Da-z
        R=(b+eta-c)*S-I(".75015")*sq(S)
        U=(I(".5")+(c-2*b)/(2*r))*S-z+I(".36")*sq(S)
        m=(-Hy*U-v*R)/j
        gt(R/e,h,'intercept')
        gt(m/e,k,'slope')
        out.append([floor(R/e),floor(m/e)])
    return out


def common(z):
    lines=[(Q(c),Q(m)) for _,_,c,m in BANDS]+[(0,Q(57)),(Q(".99720"),Q("3.25"))]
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



def transfer(z,data=DATA):
    margins=[]
    counts=[]
    for (x,y,k,u),row in zip(z[1:],data[1:],strict=True):
        need(0<k<1 and 0<u<1 and x>0,'tangent domain')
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
        center=row[4]
        cuts={Q(center+i,10**6) for i in (-4000,-2000,-1200,-660,-210,-50,50,210,660)}
        cuts=sorted({b for b in cuts if 2*E<b<57*E}|{2*E,57*E})
        counts.append(len(cuts)-1)
        for L,H in zip(cuts,cuts[1:]):
            dm=Q(".250621")-2*H-Q(".056")
            need(dm>0,'width')
            W=max(v-t*L/E for t,v,*_ in z)
            q=Q(".751")*E/dm**2
            delta=q*min(1,W+q)**2
            endpoints=[(b,linear(b)[1]) for b in (L,H)]
            div=[Q(".250622")-2*b-d for b,d in endpoints]
            need(min(div)>0,'ratio')
            M=Q("1.5")
            if all(d+Q(".125310")>=b for b,d in endpoints):
                M=max(M,min((Q(".5")+(d+Q(".125310")-b)/Q("1.732052"))/v
                          for (b,d),v in zip(endpoints,div,strict=True)))
            factor=E*min(Q(".33"),max(div))/dm**2

            def at(B):
                _,_,Z,O=linear(B)
                h=Q(".394612")+Q("2.415540")*B-13*E
                F=(y+delta-B*x/E)/(1+M*x)
                return h*Z-F*O-factor*(Q(".541")*Q(".432")**2+Q(".696")*F**2)

            c,n,p=at(0),at(-1),at(1)
            A,D=(p+n)/2-c,(p-n)/2
            least=min(at(L),at(H))
            if A>0 and L<=-D/(2*A)<=H:
                least=min(least,c-D**2/(4*A))
            margins.append(least)
        need(min(margins)>Q(".000015"),'transfer')
    return dict(checked=len(margins),least=floor(min(margins)),counts=counts)


def controls(z):
    def change(i,v,k=1):
        data=[list(row) for row in DATA]
        data[i][k]=v
        return nodes(data)
    reasons=[]
    for reason,fn in [
        ('strips',lambda:change(11,True,4)),
        ('order',lambda:change(4,11000,0)),
        ('left cap',lambda:common(change(1,46855))),
        ('seven',lambda:common(change(-1,151720))),
        ('ordinary',lambda:old.ordinary(change(-3,113800))),
        ('tangent signs',lambda:transfer(change(-1,1200,2))),
        ('transfer',lambda:transfer(change(13,86400))),
        ('small',lambda:old.small(change(-1,150900))),
        ('belt',lambda:old.low(change(1,48000))),
    ]:
        try:
            fn()
        except ValueError as err:
            need(str(err)==reason,(reason,str(err)))
            reasons.append(reason)
        else:
            raise ValueError(('accepted',reason))
    return reasons


def verify():
    z=nodes()
    return dict(status='PASS',step=255,den=10**15,nodes=len(z),bands=left(),common=common(z),
                ordinary=old.ordinary(z),small=old.small(z),belt=old.low(z),
                transfer=transfer(z),rejected=controls(z))


if __name__=='__main__':
    print(json.dumps(verify(),indent=2,sort_keys=True))
