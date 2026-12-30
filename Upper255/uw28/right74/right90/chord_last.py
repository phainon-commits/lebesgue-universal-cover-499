"""CHORD-LAST. Final-pose tests for the lower chord, independent of root selection."""
from pathlib import Path
import json,sys
sys.path.insert(0,str(Path(__file__).resolve().parents[3]/'area'))
from ball_interval import iv,span

def add(a,b):return a[0]+b[0],a[1]+b[1]
def sub(a,b):return a[0]-b[0],a[1]-b[1]
def mul(z,a):return z*a[0],z*a[1]
def J(a):return -a[1],a[0]
def dot(a,b):return a[0]*b[0]+a[1]*b[1]
def det(a,b):return dot(J(a),b)
def sq(z):return z*z
def norm(a):return dot(a,a)

H=iv('.5')
O=iv(0)
R=iv(3).root()
r=R/2
A=span('.125310885334','.125310885335')
E0=iv('.000279')
E1=iv('.0004')
e=(-r,-H)
f=(-r,H)
u=(iv(1),O)
v=(H,r)
w=(-H,r)

def Sy(a):return -a[0],a[1]
def S(a):return dot(w,a),dot((r,H),a)
def R0(a):return dot(v,a),dot((r,-H),a)

def need(c,tag):
    if not c:raise ValueError(tag)
def over(x,y,tag):need(iv(x).l>iv(y).h,tag)
def meet(x,y,tag):
    need(max(iv(x).l,iv(y).l)<=min(iv(x).h,iv(y).h),tag)
def same(a,b,tag):
    for x,y in zip(a,b):meet(x,y,tag)

def geometry(a,end,branch=1,arm=1):
    c=(1-4*a*a)/(1+4*a*a)
    g=4*a/(1+4*a*a)
    p=(c,-g)
    q=(c/2+g*r,c*r-g/2)
    co,si=c*r+g/2,c/2-g*r
    nE=Sy(p)
    nC=mul(-1,S(p))
    nA=S(q)
    Z=(H,-a)
    Zb=(iv('.25')+r*a,r/2-a/2)
    over(si,0,'angles')
    over(co,0,'angles')
    same(nE,sub(mul(co,e),mul(si,J(e))),'nE')
    same(nC,sub(mul(si,J(f)),mul(co,f)),'nC')
    same(R0(nE),mul(-1,q),'R0')
    same(R0(p),nA,'R0')
    same(S(nC),mul(-1,p),'S')
    same(Sy(nE),p,'Sy')
    meet(dot(p,Z),H,'p')
    meet(dot(q,Zb),H,'q')
    meet(dot(v,Zb),H,'v')
    meet(dot(v,J(q)),g,'tangent')
    F=mul(H/co,f)
    b=(1-sq(H-F[0])).root()-F[1]
    over(b,'.109','depth')
    over(a,b,'depth')
    Zs=(H,-b)
    l=sub(F,Zs)
    meet(norm(l),1,'F')
    over(l[1],0,'F')
    over(dot(l,f),0,'F')
    inc=dot(l,J(f))*co-dot(l,f)*si
    over(inc,0,'F slope')
    D=sub(Zb,Zs)
    Te=add(mul(H,add(Zb,Zs)),mul(branch*(1/norm(D)-iv('.25')).root(),J(D)))
    over(det(D,sub(Te,Zs)),0,'Te side')
    NT=sub(Te,Zb)
    meet(norm(NT),1,'Te radius')
    meet(norm(sub(Te,Zs)),1,'Te radius')

    def endpoint(t):
        h=H-t-dot(e,Z)
        j=(1-h*h).root()
        return add(Z,sub(mul(h,e),mul(arm*j,J(e)))),h,j
    U,h,j=endpoint(span(E0,end))
    over(h,0,'U arc')
    over(j,0,'U arc')
    NU=sub(U,Z)
    meet(norm(NU),1,'U radius')
    over(-dot(NU,J(e)),0,'U side')
    over(-NU[1],0,'U side')
    over(-NU[0],0,'U side')
    over(-NT[0],0,'T side')
    over(-NT[1],0,'T side')
    over(dot(NT,J(q)),0,'T tangent')
    over(-NT[0]*q[0]-NT[1]*q[1],0,'T span')
    d=sub(Te,U)
    over(d[0],0,'chord steps')
    over(-d[1],0,'chord steps')
    over(-dot(J(d),Te),0,'level')
    over(-dot(NU,d),0,'U cone')
    over(dot(NT,d),0,'T cone')
    over(-U[1],b,'low U')
    over(-Te[1],b,'low T')
    over(-dot(sub(Te,Zs),d),0,'outside')
    speed=co-h/j*si
    over(speed,0,'U derivative')
    lo=dot(nE,endpoint(end)[0])-H
    hi=dot(nE,Te)-H
    over(lo,'.0037','U projection')
    over(hi,'.0037','T projection')
    return dict(a=a,upper=end,s0=b,F_slope=inc,chord_x=d[0],chord_y=d[1],
                left_cone=-dot(NU,d),right_cone=dot(NT,d),outside=-dot(sub(Te,Zs),d),
                U_rate=speed,U_min=lo,T_min=hi,T_tangent=dot(NT,J(q)))

def poses(a,b,theta,gap):
    c=(1-4*a*a)/(1+4*a*a)
    g=4*a/(1+4*a*a)
    q=(c/2+g*r,c*r-g/2)
    Zb=(iv('.25')+r*a,r/2-a/2)
    Pq=sub(q,Zb)
    out=(c,g)
    over(g/(2*b),sq(c),'increasing')
    t=(2*g*b).root()-c*b
    over('.108',t,'q upper')
    over(t,'.00790','q short')
    over(dot(out,q),0,'sign sigma')
    over(-dot(out,J(q)),0,'sign t')
    reserve=dot(out,Pq)-H+t*dot(out,J(q))
    over(reserve,'.000087','negative E')
    over(gap,R*theta,'turn')
    over('.109',(1+R)*iv('.011'),'contact')
    over(iv('.011')-iv('.011')*iv('.011')*iv('.011')/6,'.010','angle')
    return dict(q_upper=t,negative_E=reserve,shift=R*theta,
                height_loss=(1+R)*iv('.011'))


def test():
    b,theta,gap=map(iv,('.0156','.0017','.0037'))
    checks=geometry(A,E1)
    checks.update(poses(A,b,theta,gap))
    for label,z in [('280',iv('.000280')),('2804',iv('.0002804'))]:
        checks['U_'+label]=geometry(A,z)['U_min']
    rejected={}
    for tag,fn in [
        ('Te side',lambda:geometry(A,E1,-1)),
        ('U side',lambda:geometry(A,E1,1,-1)),
        ('U projection',lambda:geometry(A,iv('.00041'))),
        ('depth',lambda:geometry(iv('.122'),E1)),
        ('turn',lambda:poses(A,b,iv('.0022'),gap)),
        ('q upper',lambda:poses(A,iv('.016'),theta,gap)),
        ('q short',lambda:poses(A,iv('.00001'),theta,gap)),
        ('increasing',lambda:poses(A,iv('.32'),theta,gap)),
        ('small gap',lambda:poses(A,b,theta,iv('.0029'))),
    ]:
        try: fn()
        except ValueError as ex:
            need(str(ex)==('turn' if tag=='small gap' else tag),'wrong refusal '+tag+' '+str(ex))
            rejected[tag]=str(ex)
        else:raise ValueError('false acceptance '+tag)
    return dict(status='PASS',checks={n:x.rep() for n,x in checks.items()},rejected=rejected)

if __name__=='__main__':
    print(json.dumps(test(),indent=2,sort_keys=True))
