"""Finite rational outer polygons. Every half-plane is rounded outward."""
from fractions import Fraction as F
from pathlib import Path
from functools import cmp_to_key
import argparse,os,sys,json,hashlib
from collections import Counter
from math import gcd
H=Path(__file__).resolve().parent
sys.path.insert(0,str(H.parent/'local42'/'top44'))
from top44 import chart,neg,hi,zero,Dprime
from local import S,ce,O,I,iv,half,r,u,v,w,j,k,dot,det,rot,turn,add,sub,mul,norm,sq,meet,N,L,D,top,h_of,require
from vary_roots import region,contact_data
AA='.125310885334202342200325408937543146313652273124842738957858'
GRID=10**26
AP=10**48
PARAM54=dict(step='.00001',kappa='.00002',angle='.0215',xi='.75',
    slope='350',top='7',cutoff='.0055',lip='0',
    pads={'-v':26,'C':13,'GIc':13,'PrI':50,'IT':0,'TU':210,'low':120},
    gamma=[9000,5850,3950,2750,1950,1420,1050,780],
    tail=[570,320,245,190,150,110,75,45])
def normalized(z):return mul(1/norm(z).root(),z)
def integralplane(m,b):
    """|x| and |y| <= 1. Add coefficient errors and round up."""
    def nearest(z):
        q=((z.l+z.h)*GRID+S)//(2*S)
        return q,max(z.h*GRID-q*S,q*S-z.l*GRID)
    a,p=nearest(m[0]);c,q=nearest(m[1])
    h=ce(b.h*GRID+p+q,S)+10**6
    require(h>0 and a*a+c*c>0,'half-plane')
    require(2*h>GRID*9//10 and 2*h<GRID*13//10,'offset')
    return (a,c,h)
def checkpoint():
    p=os.getenv('RESEARCH_GUARD_STOP_FILE')
    if p and Path(p).exists():raise SystemExit(75)
def deriv(c):
    g=iv('.75')+r*c
    return half-r*g/(1-sq(g)).root()
def clockwise(z):return (z[1],-z[0])
def root(z,t,m):return dot(z,t)-(1-sq(half+dot(z,m))).root()
def both(B,C):return meet(N(B),L(C))
def fval(x,lo,hi,name):
    require(iv(lo).h<x.l<=x.h<iv(hi).l,(name,x.rep(),lo,hi))
    return x

def constants(param):
    a=iv(AA)
    reg=region(a,steps=5)
    b,c,E=reg['x']
    _,Ue,Te,Z,Zb,p,q=contact_data(a,E)[0]
    G=L(D(a))
    Ic=add((-half,a),p)
    Ie=sub(Zb,q)
    Aj=dot((-turn(v,q)[0],turn(v,q)[1]),j)
    require(Aj.l>iv('.47').h and E.l>0,'orientation')
    _,_,_,R,U,Q,T,_=top(h_of(a,b,c),b,c)
    n=sub(T,Q)
    d=D(c)
    h=norm(sub(R,T)).root()
    g=norm(sub(U,R)).root()
    B_T=root(T,j,v)
    def omega(B,C,t):
        return -(r/3-B)/((r/3+a)*(B+C-t))
    # r_0 from the stationary choice of angle, with the gradient Phi at U.
    nr=sub(R,N(b));lr=sub(R,L(c))
    nu=sub(U,N(-b));lu=sub(U,L(d))
    alpha=dot(lr,k)*det(nr,n)/det(nr,lr)
    slope=dot(lr,rot(n))*dot(nr,j)/(dot(nr,rot(n))*dot(lr,k))
    # Gradient of D(chi)-C(-beta) and of the affine lower bound Phi.
    Gb=mul(1/dot(nu,j),nu)
    Gc=mul(1/dot(lu,k),lu)
    grad=add(mul(deriv(d),Gc),mul(slope,Gb))
    def reflect(z):return sub(mul(2*dot(v,z),v),z)
    delta=2*(reflect(U)[1]-b-c)
    n0=(2*reflect(U)[0],delta)
    Hp=sub(L(c),(-half,d))
    mu=delta/dot(Hp,k)
    phi=add(reflect(n0),sub(mul(delta,Gb),mul(mu*Hp[1],Gc)))
    ratio=fval(-det(phi,n)/(det(phi,grad)*alpha),'.001814','.001815','r0')
    H=(r/3-a)/(r/3+a)
    A1=(half+H)/r-1/(2*a-iv(param['angle']))
    A2=3*a/(r*(2*a-D(a)))+(H-1)/r-iv(param['discount'])
    Gt=A2*dot(n,k)
    def at_Y(z,B,C,t,m):
        vs=(C,(C-2*t)/(2*r))
        return omega(B,C,t)*dot(m,add(vs,rot(z)))
    lam=fval(det(n,grad)/det(phi,grad),'.367157','.367158','lambda')
    Gu=((at_Y(U,b,c,d,n)-lam*iv(param['xi']))*(h+g)-ratio*g*Gt)/(h+g+ratio*h)
    Gr=(g*Gt+h*Gu)/(g+h)
    top_slope=(Gt-Gu)/(h+g)
    I0=both(a,a)
    Pr=add(N(a),v)
    chart_data=dict(a=a,R=R,T=T,n=n,bt=B_T,h=h,q=q)
    zero(norm(n)-1);zero(dot(n,sub(U,T)))
    return locals()

def rows(param,N0):
    D0=constants(param)
    a,Pr,G,Ic,Ie,Ipt,Z,Zb,Ue,Te,Q,n,p,q,T=map(D0.__getitem__,
        'a Pr G Ic Ie I0 Z Zb Ue Te Q n p q T'.split())
    A1,A2,Aj,Gt,Gr,g1=map(D0.__getitem__,'A1 A2 Aj Gt Gr top_slope'.split())
    chart_data=D0['chart_data']
    e=iv(param['step']);kap=iv(param['kappa'])
    cutoff=iv(param['cutoff']);lip=iv(param['lip'])
    slope=iv(param['slope']);cap=iv(param['top'])
    pads=param['pads']
    require(half.h+(e*kap).h<iv('.51').l and all(pads.get(m,0)==0 for m in ('+u','-u','+w','-w')),'bounded box')
    def row(tag,m,b,Fm=O,pad=None,i=0,z=0):
        c=pad if pad is not None else pads.get(tag,0)
        return (integralplane(m,b+e*(Fm+kap+c*e)),tag,i,z)
    for tag,m in (('-u',neg(u)),('+u',u),('+w',w),('-w',neg(w)),('+v',v),('C',p),('E',neg(q))):
        yield row(tag,m,half)
    yield row('-v',sub(neg(v),mul(e/(a+r/3),j)),half,(r/3)/(a+r/3))
    me=normalized(clockwise(sub(Te,Ue)))
    yield row('UeTe',me,dot(me,Ue))
    yield row('TU',add(n,mul(e*g1,rot(n))),dot(n,T),Gt+g1*dot(rot(n),T))
    for tag,center,left,right,L0 in (
            ('HUe',Z,(-half,-a),Ue,14), ('TeIe',Zb,Te,Ie,28),
            ('GIc',(-half,a),G,Ic,30), ('PrI',N(a),Pr,Ipt,265),
            ('IT',Q,Ipt,T,33)):
        ml,mr=sub(left,center),sub(right,center)
        zero(norm(ml)-1);zero(norm(mr)-1)
        require(det(ml,mr).l>0 and dot(ml,mr).l>0,('arc order',tag))
        count=L0*N0
        def arc_entry(m,i,z):
            Fm=O
            if tag=='PrI':
                s,l=dot(m,v),dot(m,j)
                Fm=hi(-s+A1*l,-slope*l,-(1-s)/e+cap*l/Aj)
            if tag=='IT':Fm=A2*dot(m,k)
            return row(tag,m,dot(m,center)+1,Fm,i=i,z=z)
        for i in range(count+1):
            if i%256==0:checkpoint()
            m=normalized(add(mul(count-i,ml),mul(i,mr)))
            yield arc_entry(m,i,count)
        if tag=='PrI':
            # Positive contact direction of the translated circle.
            dh=e*(A1-cap/Aj)
            rt=sq(1+e)+sq(dh)
            x=(-dh+(1+e)*(rt-1).root())/rt
            zero((1+e)*(1-sq(x)).root()-dh*x-1)
            require(x.l>0 and x.h<iv('.05').l,'major contact')
            mm=add(mul((1-sq(x)).root(),v),mul(x,j))
            require(min(det(ml,mm).l,det(mm,mr).l)>0,'added normal')
            yield arc_entry(mm,-1,0)
    for tag,lam,L0 in (('Gamma','gamma',32),('VP','tail',96)):
        Hs=param[lam]
        count=N0*L0
        require(count%len(Hs)==0,'cells')
        for i in range(count+1):
            if i%32==0:checkpoint()
            t=iv(i)/count
            x=chart(chart_data,t,tag=='VP')
            C,B,dm=x['ty']
            m=x['ny']
            y=x['y']
            jc=A2 if tag=='VP' else (Gr+(Gt-Gr)*t)/x['ax']
            Fm=D0['at_Y'](y,-B,C,-dm,m)-x['ay']*jc
            h=min(Hs[k0] for k0 in range(len(Hs)) if k0*count<=i*len(Hs)<=(k0+1)*count)
            if tag=='VP':
                lk=dot(m,k)
                if lk.h<cutoff.l:
                    h+=pads['low']
                    Fm=lip*lk
                elif lk.l<cutoff.h:
                    # If uncertainty straddles the transition take the larger support.
                    Fm=hi(Fm,lip*lk+pads['low']*e)
            yield row(tag,m,dot(m,y),Fm,h,i,count)

def cross(p,q):return p[0]*q[1]-p[1]*q[0]
def ceildiv(x,y):return -((-x)//y)

def compare_polar(a, b):
    p, q = a[0], b[0]
    delta = p[0]*q[2] - q[0]*p[2] or p[1]*q[2] - q[1]*p[2]
    return (delta > 0) - (delta < 0)


def polar_turn(a, b, c):
    p, q, z = a[0], b[0], c[0]
    return cross(p,q)*z[2] + cross(q,z)*p[2] + cross(z,p)*q[2]


def active_edges(edges):
    """Use the exact polar hull to discard redundant half-planes."""
    unique = []
    for edge in sorted(edges, key=cmp_to_key(compare_polar)):
        require(edge[0][2] > 0, 'origin is outside a candidate half-plane')
        if not unique or compare_polar(unique[-1], edge):
            unique.append(edge)

    def chain(order):
        result = []
        for row in order:
            while len(result) >= 2 and polar_turn(result[-2], result[-1], row) <= 0:
                result.pop()
            result.append(row)
        return result[:-1]

    return chain(unique) + chain(reversed(unique))


def intersection(a, b):
    return a[2]*b[1]-a[1]*b[2], a[0]*b[2]-a[2]*b[0], cross(a,b)


def area_enclosure(vertices):
    low = high = 0
    for a, b in zip(vertices, vertices[1:] + vertices[:1]):
        value = cross(a, b)*AP
        require(value > 0 and a[2] > 0, 'invalid counterclockwise fan')
        den = a[2]*b[2]
        low += value//den
        high += ceildiv(value, den)
    return low, high


def fmt(n,unit=2*AP):
    return str(n//unit)+'.'+str((n%unit)*10**49//unit).zfill(49)
def drop_cost(planes,i):
    a,b,c=planes[i-1],planes[i],planes[(i+1)%len(planes)]
    if cross(a,c)<=0:return None
    r,s,t=intersection(a,b),intersection(b,c),intersection(a,c)
    return F(abs(cross(r,s)*t[2]+cross(s,t)*r[2]+cross(t,r)*s[2]),r[2]*s[2]*t[2])
def trim(rows,n):
    require(n<=len(rows)<=n+100,'invalid trim size')
    while len(rows)>n:
        planes=[r[0] for r in rows]
        _,j=min((cost,i) for i in range(len(rows)) if (cost:=drop_cost(planes,i)) is not None)
        del rows[j]
    return rows
def make(P,M,limit=None):
    all_rows=list(rows(P,M))
    sat=active_edges(all_rows)
    if limit is not None:trim(sat,limit)
    m=[item[0] for item in sat]
    vertices=[intersection(x,y) for x,y in zip(m[-1:]+m[:-1],m,strict=True)]
    require(len(m)>2 and all(t[2]>0 for t in vertices),'normal fan not spanning')
    lo,hi=area_enclosure(vertices)
    return dict(version=1,parameters=P,mesh=M,grid=GRID,area_unit=2*AP,count=len(m),candidates=len(all_rows),
                lower=lo,upper=hi,lowest=fmt(lo),highest=fmt(hi),
                parts=dict(Counter(item[1]for item in sat)),lines=sat)
def run(P,M,dst=None,limit=None):
    data=make(P,M,int(limit) if limit else None)
    binary=(json.dumps(data,ensure_ascii=True,separators=(',',':'))+'\n').encode('ascii')
    if dst is not None:
        path=(H/dst).resolve()
        require(path.parent==H and path.suffix=='.json' and path.drive.upper()=='E:','output path')
        if path.exists():require(path.read_bytes()==binary,'frozen result mismatch')
        else:
            with path.open('xb') as out:out.write(binary)
    print(json.dumps({k:data[k] for k in ('count','candidates','lowest','highest','parts')}|
                     dict(hash=hashlib.sha256(binary).hexdigest()),sort_keys=True))
if __name__=='__main__':
    run(PARAM54,int(sys.argv[1]),*sys.argv[2:])
