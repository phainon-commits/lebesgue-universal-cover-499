"""Stand-alone support test for the corrected 255 tables.

Only the Python standard library is used. No row generator, old index, old
support tables, or other interval module is imported. The top two equations
are enclosed here by an independent two-variable calculation. The E and d
intervals and the movement inequalities are supplied by the geometric proof.
"""
from fractions import Fraction as Q
from collections import Counter
from hashlib import sha256
from pathlib import Path
from math import isqrt, gcd
import json, sys

ROOT=Path(__file__).resolve().parent
S=10**66
K=10**26
A=Q('.125310885334202342200325408937543146313652273124842738957858')
E0=Q('.000294675103739018489922982450')
DLO=Q('.0051057893911894487378681867')
PRICE=[(0,57000000),(194000,32760000),(236000,27940000),
       (292000,23280000),(356000,19610000),(414000,16870000),
       (455000,15500000),(800000,7420000),(991200,3284000),(997200,3184000)]
LOW=[(0,0),(68,250),(70,274),(80,302),(90,330),(100,358),(110,374),
     (120,389),(130,410),(140,425),(150,440),(160,455),(170,480),(185,500)]
ARC=ROOT/'local42/major57/sol74/spin127/advance133/arc218.json'
PIN='2be6eef107df87c5df1d96942e5fcf1a69e847186fc9a1f411a91e9c5bab82a7'
B0=Q('.0368378715671511812792807558363583058')
C0=Q('.1256918459672859655071567605060094300')

def need(ok,msg):
    if not ok:raise ValueError(msg)

class I:
    __slots__=('l','h')
    def __init__(self,l,h):
        if l>h:raise ValueError('empty interval')
        self.l=l
        self.h=h
    def __add__(x,y):
        y=iv(y)
        return I(x.l+y.l,x.h+y.h)
    __radd__=__add__
    def __neg__(x):return I(-x.h,-x.l)
    def __sub__(x,y):return x+(-iv(y))
    def __rsub__(x,y):return iv(y)+(-x)
    def __mul__(x,y):
        if type(y)is int and y>=0:return I(x.l*y,x.h*y)
        y=iv(y)
        t=(x.l*y.l,x.l*y.h,x.h*y.l,x.h*y.h)
        return I(min(t)//S,-((-max(t))//S))
    __rmul__=__mul__
    def __truediv__(x,y):
        y=iv(y)
        need(y.l>0 or y.h<0,'division through zero')
        return x*I(S*S//y.h,-((-S*S)//y.l))
    def __rtruediv__(x,y):return iv(y)/x
    def root(x):
        need(x.l>0,'positive square root')
        return I(isqrt(x.l*S),1+isqrt(x.h*S-1))
    def mid(x):return I((x.l+x.h)//2,(x.l+x.h)//2)
    def mag(x):return max(abs(x.l),abs(x.h))
    def pair(x):return [x.l,x.h]

def iv(x):
    if isinstance(x,I):return x
    if type(x)is int:return I(S*x,S*x)
    y=Q(x)*S
    return I(y//1,-((-y)//1))

def box(x,rad):
    t=iv(x)
    d=iv(rad).h
    return I(t.l-d,t.h+d)

def plus(p,q):return (p[0]+q[0],p[1]+q[1])
def sub(p,q):return (p[0]-q[0],p[1]-q[1])
def vec(a,p):return (p[0]*a,p[1]*a)
def neg(p):return (-p[0],-p[1])
def J(p):return (-p[1],p[0])
def dot(p,q):return p[0]*q[0]+p[1]*q[1]
def cross(p,q):return p[0]*q[1]-p[1]*q[0]
def length(p):return dot(p,p).root()
def mirror(p):return sub(vec(2*dot(p,v),v),p)
def meet(p,q):
    d=sub(q,p)
    return plus(vec(H,plus(p,q)),vec((1/dot(d,d)-H*H).root(),J(d)))
def N(b):return plus(vec(-H,v),vec(b,j))
def L(c):return plus(vec(-H,w),vec(c,k))
def D(c):return (c-r)*H+(1-(iv('.75')+r*c)*(iv('.75')+r*c)).root()

a=iv(A)
H=iv('.5')
r=iv(3).root()*H
u=(iv(1),iv(0))
v=(H,r)
w=(-H,r)
j=J(v)
k=neg(J(w))
p=((1-4*a*a)/(1+4*a*a),-4*a/(1+4*a*a))
q=plus(vec(p[0],v),vec(p[1],j))
step=iv('.000255')
reduction=step/(a+r/3)

def equations(b,c):
    d=D(c)
    R=meet(N(b),L(c))
    U=meet(N(-b),L(d))
    z=sub(mirror(U),(iv(0),b+c))
    l=sub(R,L(a))
    h=(dot(l,l)-1).root()
    n=vec(1/dot(l,l),sub(l,vec(h,J(l))))
    t=J(n)
    f=H*H-dot(z,z),dot(n,sub(R,U))
    def diff(X,B,C,dB,dC):
        # Differentiate the two squared radii, then solve the two linear equations.
        m,s=sub(X,N(B)),sub(X,L(C))
        return vec(1/cross(m,s),sub(vec(dC*dot(s,k),J(m)),vec(dB*dot(m,j),J(s))))
    def col(db,dc):
        dr=diff(R,b,c,db,dc)
        du=diff(U,-b,d,-db,-dc*(r+2*c-d)/(r+2*d-c))
        dn=vec(-dot(n,dr)/h,t)
        return (-2*dot(z,sub(mirror(du),(iv(0),iv(db+dc)))),
                dot(dn,sub(R,U))+dot(n,sub(dr,du)))
    return f,(col(1,0),col(0,1)),n

def solve(b=B0,c=C0,rad=Q('1e-29')):
    f,(x,y),_=equations(iv(b),iv(c))
    den=cross(x,y)
    B=[(l.mid(),m.mid()) for l,m in [ (y[1]/den,-y[0]/den),(-x[1]/den,x[0]/den) ]]
    detB=cross(*B)
    need(detB.l>0 or detB.h<0,'inverse')
    _,cols,_=equations(box(b,rad),box(c,rad))
    proof=[]
    roots=[]
    for i,(row,at) in enumerate(zip(B,(b,c))):
        loss=sum((int(i==t)-dot(row,col)).mag() for t,col in enumerate(cols))
        mid=iv(at)-dot(row,f)
        move=dot(row,f).mag()
        need(loss*10**20<S and move*S+loss*iv(rad).h<iv(rad).l*S,'contraction')
        proof.append([loss,move])
        err=-((-loss*iv(rad).h)//S)
        roots.append(I(mid.l-err,mid.h+err))
    f,_,n=equations(*roots)
    need(all(x.l<=0<=x.h for x in f),'top system')
    return n,dict(bounds=[x.pair() for x in roots],normal=[x.pair() for x in n],
                  contraction=proof)

def geometry():
    Z=(H,-a)
    f=(-r,H)
    e=(-r,-H)
    R0=vec(-H/dot(f,p),f)
    s0=(1-(H-R0[0])*(H-R0[0])).root()-R0[1]
    Te=meet((H,-s0),neg(N(a)))
    def ray(E):
        z=H-E-dot(e,Z)
        return plus(Z,sub(vec(z,e),vec((1-z*z).root(),J(e))))
    E=box(E0,Q('1e-23'))
    m=H-E-dot(e,Z)
    U=ray(E)
    start=ray(I(E.l,E.l))
    velocity=sub(neg(e),vec(m/(1-m*m).root(),J(e)))
    n,result=solve()
    plane={'+u':(u,H),'-u':(neg(u),H),'+v':(v,H),'+w':(w,H),'-w':(neg(w),H),
           'C':(p,H),'E':(neg(q),H),'tilt':(sub(neg(v),vec(reduction,j)),H+reduction*r/3),
           'Balance108':(sub(neg(q),vec(iv('.005746'),J(q))),H+iv('.005746')*(a-iv(DLO)))}
    raw=ARC.read_bytes()
    need(sha256(raw).hexdigest()==PIN,'profile digest')
    doc=json.loads(raw)
    pts=doc['prices']
    need(doc['denominator']==10**8 and [s[0] for s in pts]==list(range(39,160)),'panel order')
    links={Q(y-x,h-z) for (x,h),(y,z) in zip(PRICE,PRICE[1:])}
    G=L(D(a))
    W=L(a+iv('.0006681'))
    def price(t):
        need(0<=t<=Q('.08'),'left parameter')
        if t<Q('.0195'):
            return iv(Q(max(y for i,y in LOW if 10000*t>=i),10**6))
        x=t*2000
        i=x//1
        costs=[]
        for ix in (i-1,i):
            if 39<=ix<160 and ix<=x<=ix+1:
                _,l,h,*_=pts[ix-39]
                costs.append((l+(h-l)*(x-ix))/10**8)
        return iv(max(costs))
    def exact(row):
        abc,tag,num,den=row
        need(type(abc)is list and len(abc)==3 and all(type(z)is int for z in abc)
             and abc[2]>0 and type(tag)is str and type(num)is type(den)is int,'row')
        A,B,C=abc
        m=(iv(Q(A,K)),iv(Q(B,K)))
        cost=iv(Q(C,K))
        need(den>=0 and ((den==0)==(tag not in ('tilt','left','right','top','join'))),'type')
        if tag in ('HUe','TeIe','GIc'):
            if tag=='HUe':
                ctr=Z
                need(B<=0,'lower arc')
            elif tag=='TeIe':
                ctr=neg(N(a))
                need(dot(m,J(q)).l>=0,'Te arc')
            else:
                ctr=neg(Z)
                need(dot(m,J(p)).h<=0,'G arc')
            return (cost-length(m)-dot(m,ctr)).l
        if tag=='UeTe':
            # The integer normal itself lies between the adjacent disk normals.
            need(cross(sub(U,Z),m).l>0 and cross(m,plus(Te,N(a))).l>0,'chord sector')
            need(dot(m,velocity).h<0,'chord direction')
            return min((cost-dot(m,u0)).l for u0 in (start,Te))
        if den:
            need(gcd(num,den)==1,'rational')
            t=Q(num,den)
            y=iv(t)
        if tag in plane:
            need(tag!='tilt' or t==0,'tilt')
            z,h=plane[tag]
        elif tag=='top':
            need(Q('-.022')<=t<=Q('.008823'),'long parameter')
            z=plus(n,vec(y,J(n)))
            h=length(z)+dot(z,W)
        elif tag=='left':
            z=plus(vec((1-y*y).root(),w),vec(y,k))
            h=1+dot(z,G)-y*price(t)
        else:
            if tag=='right':
                need(0<=t<=Q('.157'),'right parameter')
                cs,sn=(1-y*y).root(),y
            else:
                need(tag=='join' and t in links,'join parameter')
                cs=1/(1+y*y).root()
                sn=y*cs
                need(0<sn.l<=sn.h<iv('.157').l,'join range')
            z=plus(vec(cs,v),vec(sn,j))
            costs=[cs*i+sn*b for i,b in PRICE]
            low=I(min(s.l for s in costs),min(s.h for s in costs))/10**6
            h=1+dot(z,N(a))-step*low
        return (cost-h).l-sum(err.mag() for err in sub(m,z))
    return exact,result

def verify(filename):
    sizes={'compact186.json':499,'dense186.json':41249}
    need(filename in sizes,'filename')
    exact,result=geometry()
    raw=(ROOT/'poly58'/filename).read_bytes()
    doc=json.loads(raw)
    rows=doc['lines']
    need(len(rows)==doc['count']==sizes[filename] and doc['version']==186,'size')
    parts=Counter()
    mins={}
    examples={}
    def margin(row):
        gap=exact(row)
        need(gap>0,'strict support '+row[1])
        return gap
    for i,row in enumerate(rows):
        gap=margin(row)
        tag=row[1]
        parts[tag]+=1
        if tag not in mins or gap<mins[tag][0]:
            mins[tag]=(gap,i)
            examples[tag]=row
    need(set(parts)==set('HUe UeTe TeIe GIc C E Balance108 +u -u +v +w -w right join tilt left top'.split()),'families')
    for tag in 'UeTe C E Balance108 +u -u +v +w -w tilt'.split():need(parts[tag]==1,'single')
    need(parts['join']==9,'joins')
    bad=[]
    def reject(key,fn):
        try:fn()
        except ValueError as e:
            need(str(e)==key,('wrong rejection',key,e.args))
            bad.append(key)
        else:raise ValueError('unexpected acceptance '+key)
    for tag,row in sorted(examples.items()):
        (x,y,z),_,s,t=row
        drop=mins[tag][0]*K//S+1
        reject('strict support '+tag,lambda:margin([[x,y,z-drop],tag,s,t]))
    for tag,x,y in [('right',158,1000),('top',9,1000),('join',17,100),('left',81,1000)]:
        z=Q(x,y)
        reason={'top':'long'}.get(tag,tag)+' parameter'
        reject(reason,lambda:margin([examples[tag][0],tag,z.numerator,z.denominator]))
    reject('contraction',lambda:solve(b=B0+Q('1e-20')))
    reject('division through zero',lambda:1/box(0,1))
    reject('positive square root',lambda:box(1,1).root())
    return dict(status='PASS',sha256=sha256(raw).hexdigest(),count=len(rows),families=parts,
                scale=S,top=result,minimum=min(mins.values())[0],margins=mins,rejected=bad)

if __name__=='__main__':
    need(len(sys.argv)==2,'one table')
    print(json.dumps(verify(sys.argv[1]),sort_keys=True))
