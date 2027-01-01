"""New lower chord. Rigorous bounds for the reflected near-critical placement."""
from pathlib import Path
import sys, json
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'area'))
from ball_interval import I,iv,span,norm,SCALE,half as H,O,ceildiv

A="0.125310885334202342200325408937543146313652273124842738957858"
TAN="0.0537"
E0="0.000280"
r=iv(3).root()/2
j=(-r,H)
V=(H,r)
k=(r,H)
W=(-H,r)
F=(-r,H)
D=(-r,-H)
N0=tuple(-x/2 for x in V)


def check(ok,tag):
    if not ok:
        raise ValueError(tag)


def lt(x,y,tag):
    check(iv(x).h<iv(y).l,tag)


def meet(x,y,tag):
    check(iv(x).l<=iv(y).h and iv(y).l<=iv(x).h,tag)


def mag(x):
    x=iv(x)
    return I(0,max(-x.l,x.h))


def J(p):
    return -p[1],p[0]


def add(p,q):
    return p[0]+q[0],p[1]+q[1]


def mul(a,p):
    return a*p[0],a*p[1]


def sub(p,q):
    return p[0]-q[0],p[1]-q[1]


def dot(p,q):
    return p[0]*q[0]+p[1]*q[1]


def det(p,q):
    return dot(J(p),q)


def absvec(p):
    return (mag(p[0])*mag(p[0])+mag(p[1])*mag(p[1])).root()


def turn(z,p):
    return add(mul(z[0],p),mul(z[1],J(p)))


def left(P,Q):
    d=sub(Q,P)
    return add(mul(H,add(P,Q)),mul((1/norm(d)-H/2).root(),J(d)))


def base(a,E,t):
    Z=(H,-a)
    p=((1-4*a*a)/(1+4*a*a),-4*a/(1+4*a*a))
    q=turn(V,p)
    n=sub(mul(2*dot(V,q),V),q)
    R0=mul(-H/dot(p,F),F)
    s0=(1-(H-R0[0])*(H-R0[0])).root()-R0[1]
    Q=mul(-1,add(N0,mul(a,j)))
    Te=left((H,-s0),Q)
    m=H-E-dot(D,Z)
    U=add(Z,sub(mul(m,D),mul((1-m*m).root(),J(D))))
    ze=dot(D,Te)-H
    rho=2*E/(E+ze)
    Delta=mul(rho,sub(Te,U))
    kap=dot(J(D),Delta)*dot(J(D),Delta)/(4*E)
    Bc=2*(1-E)/(1-2*E+(1+4*kap*(1-E)).root())
    dc=(1-2*kap*Bc-2*E*(1-Bc))/(1+2*kap*Bc-2*E*(1-Bc))
    Yc=add(U,mul(Bc,Delta))
    def slope(y):
        h=H-y[0]
        z=(1-h*h).root()
        return y[1]+z,Delta[1]+h*Delta[0]/z
    lo,f0=slope(U)
    D1,f1=slope(Yc)
    meet(lo,-a,'left end')
    Nd=add(N0,mul(D1,j))
    P=left(U,Nd)
    s=H-dot(n,Nd)
    sq=(1-s*s).root()
    qm=dot(J(n),Nd)-sq
    Y=add(mul(H,n),mul(qm,J(n)))
    C=s*dot(n,j)/sq-dot(J(n),j)
    p1,p2=sub(P,U),sub(P,Nd)
    cs=((1-t*t)/(1+t*t),2*t/(1+t*t))
    B,A1,F1=[turn(cs,p_) for p_ in ((r,H),(O,iv(1)),F)]
    den=det(p1,p2)
    lam,mu=det(B,p2)/den,det(p1,B)/den
    CA=C*dot(A1,J(n))+mu*dot(p2,j)
    M=-lam*dot(p1,Delta)-F1[1]*f0+CA*f1*dc
    sB,sA,sF=dot(B,P)-H,dot(A1,Y)-H,dot(F1,Z)+H
    gap=sB+sF-sA
    return locals()


def geometry(a=span(".125310885334",".125310885335"),E=iv(E0),t=iv(TAN)):
    B=base(a,E,t)
    lt(0,B["ze"],"zeta")
    lt(0,B["den"],"det")
    for key in "qm dc f1 C lam mu".split():
        lt(0,B[key],key)
    lt(0,dot(B['A1'],J(B['n'])),'An')
    lt(0,dot(B['A1'],B['n']),'An2')
    lt(dot(B["p1"],B["Delta"]),0,"disk1")
    lt(dot(B["p2"],j),0,"disk2")
    lt(0,B["gap"],"gap positive")
    lt(B["gap"],".00000277","gap")
    lt(".000515",B["M"],"M")
    lt(".837",B["CA"],"CA")
    g=iv(".00000277")
    sm=g/B["M"]
    dd=B['f0']*sm
    db=(g+B['F1'][1]*dd)/B["CA"]
    lt(sm,'.0054','s')
    lt(dd,'.000039','d')
    lt(db,'.000023','b')
    return B,sm,dd,db,g

def force(a=span(".125310885334",".125310885335"),E=iv(E0),t=iv(TAN)):
    b,sm,dd,db,g=geometry(a,E,t)
    # Absolute bounds for the two support errors governing the translation.
    rF=b['F1'][1]*dd
    rA=g+rF-b["mu"]*dot(b['p2'],j)*db
    lt(0,rF,'F sin')
    shift=(rA*rA+((rF+g+rA/2)/r)*((rF+g+rA/2)/r)).root()
    lt(shift,'.000040','shift')
    A1=b['A1']
    def mat(z):
        return -dot(A1,z),dot(J(A1),z)
    def pose(z):
        return add(mat(z),(b['sA'],(b['sA']/2-b['sF'])/r))
    for i,n0 in enumerate((A1,b['B'],b['F1'])):
        dst=((-iv(1),O),mul(-1,V),W)[i]
        for x,y in zip(mat(n0),dst):
            meet(x,y,'mirror')
    # B contact via the active first/second disk multipliers.
    b0=dot(j,pose(b['P']))
    b1=(2*g/b["lam"]).root()+sm*norm(b['Delta']).root()+shift
    lt('.075',b0-b1,'b lower')
    lt(b0+b1,'.090','b upper')
    # -w and -u contacts by a single diameter and the A projection.
    c0=dot(k,pose(b['Z']))
    c1=(2*g).root()+dd+shift
    lt(c0+c1,'-.07','c upper')
    d0=pose(b['Y'])[1]
    d1=(2*g).root()+g/dot(A1,b['n'])+g/dot(A1,J(b['n']))+shift
    lt(0,d0-d1,'d lower')
    # Two further certificates for opposite contact directions.
    Eref=iv('.47847'),iv('.20906')
    e1=absvec(sub(Eref,pose(b['Nd'])))+db+shift
    lt(e1,'.0001','E center')
    m=mat(J(b['p']))
    ref=iv('-.38150'),iv('.35386')
    gap=-b['p'][1]*dd
    c2=absvec(sub(ref,pose(sub(b["Z"],b['p']))))+shift+gap+iv('.47')*(dd+(2*gap).root())
    lt(c2,'.0031','C center')
    return dict(M=b['M'],CA=b['CA'],L=b['gap'],s=sm,dd=dd,db=db,shift=shift,
                b_lo=b0-b1,b_hi=b0+b1,c_hi=c0+c1,d_lo=d0-d1,E_err=e1,
                C_err=c2,m_x=m[0],m_y=m[1])

def line(E=iv(E0)):
    data=base(iv(A),E,iv(TAN))
    p,q=data['U'],data['Te']
    m=mul(-1,J(sub(q,p)))
    m=mul(1/norm(m).root(),m)
    price=dot(m,p)
    meet(price,dot(m,q),'line')
    K=10**26
    u,v=[x.l*K//SCALE for x in m]
    b=ceildiv((price.h+m[0].h+m[1].h)*K,SCALE)-u-v
    return [u,v,b]


def rowcheck(t):
    if type(t)!=list or len(t)!=3 or not all(type(z)==int for z in t):
        raise ValueError('line type')
    x,y,b=t
    if b<=0 or x==y==0:
        raise ValueError('degenerate')
    # Five exact walls by rounding on [-1,1]^2.
    K=10**26
    if abs(x)*2 in (K,2*K):
        for p in [(iv(1),O),(iv(-1),O),V,W,mul(-1,W)]:
            if (H*K+mag(x-K*p[0])+mag(y-K*p[1])).h<=SCALE*b:
                return 'wall'
    # The nonparallel inequalities use the actual normal, not its angle tag.
    n=x*x+y*y
    def price(rem,k=1000000):
        return rem>=0 and rem*rem>=k*k*n
    def ok(center):
        rem=SCALE*b-center.h
        return price(rem,SCALE)
    if y<=0 and x<0:
        if price(2*b-x,2):
            return 'minus-u'
        if price(100000*b-47847*x-20906*y,100010):
            return 'N'
        v=dot(t,V)
        l=dot(t,j)
        if v.h<=0 and l.h<=0 and ok(iv('.499997')*v+iv('.075')*l):
            return 'tilt'
    if y<0 and x>0:
        # QJp in a closed radius 2e-6 box about the rounded vector below.
        proj=abs(826224*x+563341*y)+2*(abs(x)+abs(y))
        if proj*proj<=470000**2*n and price(100000*b+38150*x-35386*y,100310):
            return 'C'
    if y>0:
        v,l=dot(t,V),dot(t,j)
        if v.l>=0 and l.l>=0 and ok(-H*v+iv('.09')*l):
            return 'right'
        w,ell=dot(t,W),dot(t,k)
        if ell.l>=0 and ok(-H*w-iv('.07')*ell):
            return 'left'
    raise ValueError('uncovered normal')


def run_geometry():
    x=force()
    for name,target in (('m_x','-.826224'),('m_y','-.563341')):
        lt(mag(x[name]-iv(target)),'.000002','round')
    return dict(bounds={k:v.rep() for k,v in x.items()},line=line())

def vertex(p,q):
    l=p[0]*q[1]-p[1]*q[0]
    check(l>0,'normal order')
    return p[2]*q[1]-p[1]*q[2],p[0]*q[2]-p[2]*q[0],l


def geometry_area(rows):
    check(len(rows)>=3,'count')
    S=10**50
    f=vertex(rows[-1],rows[0])
    wraps=lo=hi=0
    for i,p in enumerate(rows):
        q=rows[(i+1)%len(rows)]
        check(type(p)==list and len(p)==3 and all(type(x)==int for x in p),'normal')
        check(p[2]>0,'origin')
        wraps+=int(p[1]<0<=q[1])
        g=vertex(p,q)
        a,b,c=f
        d,e,l=g
        z=a*e-b*d
        check(z>0,'edge')
        lo+=(z*S)//(l*c)
        hi+=ceildiv(z*S,l*c)
        f=g
    check(wraps==1,'wraps')
    return (lo,hi,2*S)


def show(x):
    p=x*5
    return str(p//10**51)+'.'+str(p%10**51).zfill(51)


def test_rows(rows):
    stats={}
    for row in rows:
        cat=rowcheck(row)
        stats[cat]=stats.get(cat,0)+1
    return stats

def revised(base_rows,custom=None):
    idx=[i for i,p in enumerate(base_rows) if p[1]=='UeTe']
    check(len(idx)==1,'old chord')
    candidate=line()
    if custom is not None:
        check(type(custom)==list and all(type(i)==int for i in custom) and candidate==custom,'outward')
    return [candidate if i==idx[0] else row[0] for i,row in enumerate(base_rows)]


def depth(keys):
    import hashlib
    return hashlib.sha256(json.dumps(keys,sort_keys=True,separators=(',',':'),ensure_ascii=True).encode()).hexdigest()


def proof(old,doc,target):
    from fractions import Fraction as Q
    check(set(doc)=={'version','prior','normal','count','low','high','rows'},'fields')
    check(doc['version']==152 and doc['prior']==depth(old),'prior')
    rows=doc['rows']
    check(type(doc['count']) is int and doc['count']==len(old['lines'])==len(rows),'size')
    check(revised(old['lines'],doc['normal'])==rows,'source')
    verified=test_rows(rows)
    lo,hi,den=geometry_area(rows)
    check(show(lo)==doc['low'] and show(hi)==doc['high'],'area')
    check(Q(hi,den)<Q(target),'limit')
    a,b,D_=geometry_area([x[0] for x in old['lines']])
    check(den==D_ and hi<a,'improvement')
    return dict(count=len(rows),revised=depth(doc),supports=verified,area=[show(lo),show(hi)],
                gain=[show(a-hi),show(b-lo)])


def build(old):
    rows=revised(old['lines'])
    lo,hi,_=geometry_area(rows)
    return dict(version=152,prior=depth(old),normal=line(),count=len(rows),
                low=show(lo),high=show(hi),rows=rows)


def checks():
    old={'lines':[[[x,y,10**26],s,0,0] for x,y,s in (
        (10**26,0,'east'),(0,10**26,'north'),(-10**26,0,'UeTe'),(0,-10**26,'south'))]}
    key='UeTe'
    toy={'prior':depth(old),'normal':line(),'version':152,'count':4,'rows':revised(old['lines']),
         'low':'0','high':'1'}
    normals=[[2,0,1],[0,2,1],[-2,0,1],[0,-2,1]]
    bad=[]
    for why,f in (
        ('gap positive',lambda:force(E=iv('.00027970'))),
        ('gap',lambda:force(E=iv('.00028005'))),
        ('gap',lambda:force(t=iv('.052'))),
        ('line type',lambda:rowcheck((1,0,1))),
        ('line type',lambda:rowcheck([True,0,1])),
        ('degenerate',lambda:rowcheck([0,0,1])),
        ('degenerate',lambda:rowcheck([1,0,-1])),
        ('uncovered normal',lambda:rowcheck([10**26,0,5*10**25-1])),
        ('uncovered normal',lambda:rowcheck([-1000,-112,498])),
        ('uncovered normal',lambda:rowcheck([882,-471,499])),
        ('uncovered normal',lambda:rowcheck([-501,-866,500])),
        ('normal order',lambda:geometry_area(normals[::-1])),
        ('wraps',lambda:geometry_area(normals*2)),
        ('edge',lambda:geometry_area(normals[:1]+[[1,1,10]]+normals[1:])),
        ('count',lambda:geometry_area(normals[:2])),
        ('prior',lambda:proof(old,dict(toy,prior='wrong'),'1')),
        ('source',lambda:proof(old,dict(toy,rows=toy['rows'][::-1]),'1')),
        ('fields',lambda:proof(old,dict(toy,unsafe=True),'1')),
        ('size',lambda:proof(old,dict(toy,count=4.0),'1')),
        ('old chord',lambda:revised([])),
        ('old chord',lambda:revised([[None,key],[None,key]])),
        ('outward',lambda:revised(old['lines'],[0,0,1])),
    ):
        try:
            f()
        except ValueError as ex:
            check(str(ex)==why,'wrong refusal '+str(ex)+' instead of '+why)
            bad.append(why)
        else:
            raise ArithmeticError('missed '+why)
    return bad


def controls(old,doc):
    hi=doc['high']
    err=[*doc['normal'][:2],doc['normal'][2]-1]
    bad=[]
    for tag,p in (
        ('area',dict(doc,low='0')),
        ('outward',dict(doc,normal=err)),
        ('source',dict(doc,rows=[err,*doc['rows'][1:]])),
        ('limit',doc)):
        try:
            proof(old,p,hi)
        except ValueError as ex:
            check(str(ex)==tag,'wrong refusal')
            bad.append(tag)
        else:
            raise ArithmeticError('unexpected success')
    return bad


if __name__=='__main__':
    print(json.dumps(dict(status='PASS',**run_geometry(),rejected=checks()),sort_keys=True))
