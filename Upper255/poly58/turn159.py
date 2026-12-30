"""Attainment of the nine-arc bound by a tilted plane and two possible turns."""
from pathlib import Path
import json,sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from chord152 import (iv,span,H as half,O,r,N0,add,mul,sub,dot,turn,j,check as require,
                       SCALE,A,J as rot90,ceildiv)

from cone158 import geometry,ROOT,LO


def sq(x):
    return x*x


def N(y):
    return add(N0,mul(y,j))


def D(a):
    return -r/2+a/2+(1-sq(iv('.75')+r*a)).root()


def middle(a=span('.125310885334','.125310885335')):
    p=((1-4*a*a)/(1+4*a*a),-4*a/(1+4*a*a))
    return dict(a=a,p=p,q=turn((half,r),p))


SLOPE='.005746'
DEPTH=LO


def plane():
    G=middle(iv(A))
    a,q=G['a'],G['q']
    b,t=iv(SLOPE),iv(DEPTH)
    M=sub(mul(-1,q),mul(b,rot90(q)))
    price=half+b*(a-t)
    K=10**26
    x,y=[m.l*K//SCALE for m in M]
    return [x,y,ceildiv((price.h+M[0].h+M[1].h)*K,SCALE)-x-y]


def verify(G,tilt=SLOPE,fraction='.99863',contact='.001755',credit='.31',
           high='.000426',ceiling='.000442',angle='.0964',base='.06045',
           dmax='.14252',trigger='.00832',depth=ROOT,limit='.000096',
           expected='-.006',control='.094',rem='.192',low_height='.00030'):
    checks={}
    def ck(name,x,lo=0):
        require(name not in checks,name)
        require(x.l>iv(lo).h,(name,x.rep(),'>',str(lo)))
        checks[name]=x.rep()

    a,p,q=(G[key]for key in ('a','p','q'))
    X,Y=add(N(a),q)
    px,g=p[0],-p[1]
    qx,qy=q
    S,G1=qx+qy/(2*r),qy/r
    be,de=iv(tilt),iv(depth)
    e=iv('.0001')
    eps=e/(a+r/3)
    zeta=1-be*px/g
    T=(2*g*iv('.0156')).root()-px*iv('.0156')
    k0=e/(g+eps*px)
    l0=(px-g*eps)/(g+eps*px)
    credit=iv(credit)*e
    y0=iv(contact)
    fbar=iv(fraction)
    h=iv(high)
    top=iv(ceiling)
    mid=iv('.0011')
    end=iv('.0017')
    near=iv(trigger)
    far=iv('.0093')
    b=iv(base)
    wide=iv('.159')
    m=iv(dmax)
    g0=iv('.0008')
    x=iv(angle)
    cut=iv('.024')

    def f(t):
        return Y+qx*t-(1-sq(X+half-qy*t)).root()

    # Static and unchanged postures, including the third-angle choices.
    ck('dominates balance',be-iv('.00561'))
    ck('static denominator',zeta)
    ck('turn envelope',iv('.01')-be)
    ck('cone coefficient',l0)
    ck('cone width',1-be*l0)
    ck('cone credit',credit-be*(de+k0)/(1-be*l0))
    ck('other side',iv('.000087')-credit)
    ck('unchanged negative turns',iv('.9')*e-credit)
    ck('unchanged third turn',iv('.966')*iv('.66')*e-credit)
    ck('unchanged rerouting',iv('3.93')*e*(a-iv('.108')+S*(D(a)-iv('.0013'))
       -G1*a-iv('.696')*iv('3.93')*e)-credit)
    tmax=de+be/2
    sigma=be*de/zeta
    ck('t0 cap',iv('.00798')-tmax)
    ck('static sigma',iv('.000030')-sigma)
    ck('static d',f(tmax),'.001')
    ck('q contact ceiling',T-far)
    ck('q contact lower derivative',X+half-qy*T-qx)
    ck('static chord threshold',iv('.017')-sigma)
    lam=1-g*de
    ck('static projection',a+px*de-(1-sq(lam)).root()-b)
    ck('static projection sign',(g-be*px)*lam-(px+be*g)*(1-sq(lam)).root())
    ck('full projection sign',(g-be*px)*(1-sq(x)/2)-(px+be*g)*x)
    mx=iv('.75')+r*a
    my=(1-sq(mx)).root()
    dx,dy=mx*qx+my*qy,my*qx-mx*qy
    ck('reflection sign',-dy)
    ck('reflection interval',my-x)
    ck('static upper d',m-D(a)-(dx-dy*px/g)*sigma/my)
    ck('separate branch',b+a-iv('.0156')-m-g0)
    # Direct projection in the pulled-back normal at a positive angle.
    S1=S-be*(qy-qx/(2*r))
    G2=G1+be*qx/r
    A=a*(1-G2)-be/2
    tau=iv(rem)
    C=(S1+G2-1)/2-be*a
    ck('u coefficient',S1)
    ck('w coefficient',G2)
    ck('positive quadratic',C)
    ck('positive A',A)
    ck('quadratic bound',tau-C/2-(A+S1*wide)*mid/6)
    ck('positive Jq',be*(1-sq(mid)/2)-mid)
    ck('positive q',(1-sq(mid)/6)-mid/2)
    ck('increase of zeta',be+px/g-1)
    H=fbar*e
    ds=f(y0)
    J=X+half-qy*y0
    L=qy*J/(1-sq(J)).root()-qx
    ck('contact interior',y0)
    ck('tangent slope',L)
    ck('low contact',ds)
    ck('contact upper',cut-ds)
    ck('low turn denominator',2*a-cut)
    ck('low turn limit',top-H/(2*a-cut))
    ck('angle order',mid-top)
    ck('positive base',H)
    ck('positive high turn',h-eps)
    ck('high turn limit',top-h)
    ck('angle ceiling',end-mid)
    ck('convex turn',(A+2*a*S1)*(2*a-cut)-3*tau*H)
    t=H/(2*a-ds)
    price=t*(A+S1*ds)-tau*sq(t)
    derivative=t*(S1+(A+S1*ds-2*tau*t)/(2*a-ds))
    w=L*derivative
    ck('low derivative',w)
    ck('low direction',be*(1-sq(top)/2)-top-w)
    ck('low endpoint',price+w*y0-sq(w)/(2*zeta)-be*de)
    ck('high endpoint',h*(A+S1*cut)-tau*sq(h)-be*de)
    u=mid*S1*L
    ck('upper direction',be*(1-sq(mid)/2)-mid-u)
    ck('middle endpoint',mid*(A+S1*ds)-tau*sq(mid)+u*y0-sq(u)/(2*zeta)-be*de)
    ck('motion at negative d',sq(iv('.26'))-sq(iv('.109'))-sq((iv('.109')+2*a)/(2*r)))
    for name,t in (('low',b),('high',a)):
        ck('motion at positive d '+name,sq(iv('.26'))-sq(wide)-sq((wide-2*t)/(2*r)))
    ck('small movement',iv('.85')-iv('.26')-1/(2*r))
    ck('contact movement',iv('.77')-half-iv('.26')-iv('.501')*end)
    ck('near trigger',near-tmax-iv('.77')*top)
    ck('far trigger',far-tmax-iv('.77')*end)
    ck('near d',f(near),low_height)
    ck('far d',f(far),'-0.002')
    ck('far margin',mid*(a-far-S*iv('.002')-G1*a-iv('.696')*end)-credit)
    ck('near E',a-near-G1*a-iv('.696')*top)

    # Turn caps for every unchanged line.
    ck('saturation lower',e*(1-2*eps-14*e)-eps*(2*a+iv('.109')))
    ck('ordinary clipped root',iv('2.6591974')*e-iv('.622')*h)
    ck('new ordinary low root',iv('2.6591974')*e-(half+(2*cut-a)/(2*r)+iv('.434')*top)*top)
    ck('PrI monotone',g0-iv('1.502')*top)
    ck('low dominates tilt',H/(2*a)-eps)
    move=iv('.85')*top+iv('.791')*sq(top)
    alpha=eps/(2*r)
    slope=alpha*(a+cut)-eps/2
    ck('turn slope',-slope)
    ck('cosine motion',(1-sq(top)/6)*e*(1-2*eps-14*e)-eps*(2*a+iv('.109')))
    ck('fraction (saturation)',fbar-(1-2*eps-14*e))
    ck('C projected normal',1-sq(mid)/2+be*(1-sq(mid)/6)-iv('.5'))
    ck('small turn speed',(2*a-wide-eps)*(1-sq(top)/2))
    ck('blend and scale',iv('.009')-be)
    ck('second-angle residual',iv('.04')-de)
    ck('ordinary cap floor',iv('.024')-iv(low_height))
    ck('turn angle derivative',2*a-wide-eps)
    ck('turn coefficient',eps/2-alpha*(a+wide))
    cost=sq(eps)/2+(iv('.75')+eps*a/2)*sq(top)
    ck('low tilt',e-H-cost-slope*H/(2*a)*(1-sq(top)/6))
    ck('high tilt',e-(2*a-cut)*h-cost)
    ck('positive u',iv(low_height)-move-top+iv('.001'))
    ck('upper sign',1-top/(2*r))
    for name,coord,t in (('low c',cut,top),('high c',wide,h)):
        ck(name,iv('.000261')-t*(half+(2*coord-a)/(2*r))-iv('.434')*sq(t))
    ck('new upper threshold',iv('.12557681')-a-iv('.000261'))
    c0,c1=px*qy-g*qx,px*qx+g*qy
    ck('C sign',c0-c1*top)
    ck('C d',px-g/(2*r))
    F=px*X+g*Y-half-c0*T
    V=g*X-px*Y-c1*T+(px-g/(2*r))*wide+g*a/r
    ck('C static',F,'.000087')
    ck('C speed',V)
    ck('C short',F-V*top-iv('.791')*sq(top),'.00003')

    # For small determinant, the same balance root covers the extra line.
    speed=1-sq(x)/6
    low_lam=(2*g*de).root()
    error=sq(x-low_lam)/(2*x*speed)
    cm=m+g0-b
    dm=2*b-g0
    ck('large root order',x-top)
    ck('root sine range',speed,'.998')
    ck('root active error',x-low_lam)
    ck('root onset',dm-cut)
    ck('root minimum d',dm,'.120')
    ck('root c range',iv('.083')-cm)
    ck('root v shift',dm+b-x/(2*speed))
    ck('root b at short',a-iv('.0156')-cm-h/2)
    ck('root b at zero',a-iv('.0156')-x/(4*speed)-m+b)
    ck('root b min',b*(1-sq(x)/2)-(half+(m+cm)/(2*r))*x,expected)
    ck('root b switch',iv(expected)+b)
    ck('root d min',dm*(1-sq(x)/2)-x/2-(2*cm*x+iv('.75')*sq(x))/(2*r))
    ck('root c sign',2*dm-cm-iv('1.5')*x/(2*speed))
    ck('root c min',b*(1-sq(x)/2)-x/2)
    ck('root c max',a-m+b-(iv('.25')+(2*m-b)/(2*r))*x-error)
    ck('root c at short',a-cm-(half+(2*m-b)/(2*r))*h)
    cost=x/(2*speed)
    margin=a-tmax+S*dm-G1*cm-(1+S+G1)*cost/2
    ck('root E+',margin*h*speed-credit)
    ck('root C- coefficient',qx-qy/(2*r))
    margin=a-tmax+(qx-qy/(2*r))*dm+G1*b-(1+S)*cost/2
    ck('root C-',margin*h*speed-sigma)
    margin=px*X+g*Y-half-c0*tmax
    rate=g*X-px*Y-c0*sigma-c1*tmax+(px+g/(2*r))*dm-g*cm/r-(1+px+3*g/(2*r))*cost/2
    ck('root E- rate',rate)
    ck('root E-',margin*(1-sq(x)/2)-credit)

    # If neither handedness supplies a root, use the larger orientation.
    # The two costs depend on one and the same opposite failed contact.
    actual=geometry(de)
    Ds=actual['D']
    mx,my=actual['mx'],actual['my']
    dx,dy=mx*qx+my*qy,my*qx-mx*qy
    co,si=actual['A']/actual['R'],actual['G']/actual['R']
    ck('exact upper orientation',x-si/(1-sq(x)/6))
    ck('terminal upper sign',-dy)
    ck('terminal joint width',my-x)
    loss=1-co
    sl=(1-sq(lam)).root()
    excess=1-co*lam-si*sl
    ck('terminal order',si-sl)
    ck('terminal excess',excess)
    ck('cosine order',co)
    rv=((g-be*px)*lam-(px+be*g)*sl)/sl
    rd=(dx*be-dy)/my
    ck('joint limiting height',m-Ds)
    ck('simultaneous charge',rv-rd,5)
    ck('positive height cost',rd)
    ck('simultaneous cap',m-Ds-rd*(de+px*sigma/g))
    cap=iv(limit)
    base_F=(2*b-Ds)*si+loss/2-excess
    ck('terminal F',base_F+cap)
    ck('terminal cap',cap)
    # v projection and translation in the u,w-centred image.
    U=m*si-loss/2
    Vmin=loss/2+b*si-excess
    y_min=(2*Vmin-U)/(2*r)
    y_max=(U+2*(-b*si+loss/2))/(2*r)
    ck('terminal vertical',y_min)
    ck('terminal projection sign',Vmin)
    # Use exact w-angle comparison at m against the true -u_contact.
    mr=mx*co+my*si
    mt=my*co-mx*si
    ck('terminal tangent coefficient',mt)
    ck('terminal normal coefficient',mr)
    dl=Ds*co-si/2-co*cap/si
    dh=m*co-si/2+mr*cap/mt
    final_min=dl+y_min-cap/(2*r)
    final_max=dh+y_max
    ck('terminal b lower',final_min,control)
    ck('terminal b upper',a-iv('.0156')-final_max)
    ck('terminal tilt normal',si-eps*co)
    ck('terminal tilt origin',my*(co+eps*si)-mx*(si-eps*co))
    ck('terminal tilt combined',(1-alpha)*rv*si-rd*(si-eps*co))
    ck('terminal gradient',1-alpha)
    ck('terminal d',b*(1-sq(x)/2)-x/2-cap/r)
    ck('terminal c',a+iv(expected)-cap/(2*r))
    # Pull back E+ and C+ after the extra turn.
    ss=px/2-r*g
    cs=r*px+g/2
    ck('sigma sign',ss)
    ck('angle greater than twice sigma',si*cs/(1+co)-ss)
    ck('positive cosine',cs)
    ck('terminal C+',half*((co*cs+si*ss)/cs-1)-ss*U+cs*y_min-g*cap/r,'.001')
    tn=span(-px*sigma/g,de)
    z=add(add(N(a),mul(span(0,sigma),q)),mul(tn,rot90(q)))
    mirror=(-z[0],z[1])
    E0=dot(p,turn((co,si),mirror))+px*(dm*si-loss/2)-g*y_max-half
    ck('terminal E+',E0-qy*cap/r,'.001')
    ck('terminal E distance',iv('.001')-credit)
    ck('tilt for centered',r/3-a-eps/2)
    require(iv('.0156').rep()==(e*156).rep(),'static exclusion')
    ck('upper dominance',iv('.125577')-a)
    def wedge(beta,delta):
        return beta*sq(delta+k0)/(2*(1-beta*l0))
    price=wedge(be,de)
    old=wedge(iv('.00561'),iv('.00497'))
    prev=wedge(iv('.00586'),iv('.00497'))
    ck('wedge gain',price-old,'.000000005')
    ck('wedge gain T',price-prev,'.000000002')
    ck('intersection T',be*(de+k0)/(1-be*l0)-iv('.00586')*(iv('.00497')+k0)/(1-iv('.00586')*l0))
    prior=wedge(iv('.00572'),iv('.0051'))
    ck('incline improvement',be-iv('.00572'))
    ck('threshold improvement',de-iv('.0051'))
    ck('wedge gain 157',price-prior,'.00000000055')
    ck('diameter residual',iv('.009')-be)
    return dict(orientation=[co.rep(),si.rep()],gain157=(price-prior).rep(),checks=checks,slope=be.rep(),depth=de.rep(),wedge=price.rep(),line=plane(),
                gain=(price-old).rep(),gain_T=(price-prev).rep(),F=base_F.rep())

def all_checks():
    G=middle(iv(A))
    good=verify(G)
    require(len(good['checks'])==147,'check count')
    rejected={}
    samples=(dict(tilt='.00561'),dict(tilt='.005747'),dict(fraction='.9985'),dict(fraction='.99865'),dict(credit='.30'),dict(contact='.003'),dict(trigger='.00831'),dict(angle='.085'),dict(angle='.110'),dict(high='.000427'),dict(dmax='.14247'),dict(dmax='.1425'),dict(base='.06046'),dict(limit='.000093'),dict(limit='.0002'),dict(control='.095'),dict(rem='.1919'),dict(rem='.21'),dict(depth='.00515'),dict(depth='.00501'),dict(ceiling='.000431'),dict(expected='0'),dict(low_height='.00034'))
    reasons=['dominates balance','low endpoint','low endpoint','low tilt','cone credit',
             'low endpoint','near trigger','exact upper orientation','root sine range',
             'high c','static upper d','simultaneous cap','static projection','terminal F',
             'terminal b lower','terminal b lower','quadratic bound','low endpoint',
             'cone credit','exact upper orientation','low turn limit','root b min','near d']
    for args,why in zip(samples,reasons,strict=True):
        try:
            verify(G,**args)
        except ValueError as exc:
            require(isinstance(exc.args[0],tuple) and exc.args[0][0]==why,
                    (args,'incorrect rejection',exc.args))
            rejected[str(args)]=why
        else:
            raise ValueError((args,'unexpected acceptance'))
    return dict(status='PASS',rejected=rejected,**good)


if __name__=='__main__':
    print(json.dumps(all_checks(),sort_keys=True))
