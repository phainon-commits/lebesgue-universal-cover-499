"""A rational outer table at e=.000270. All dynamical choices precede rounding."""
from pathlib import Path
from fractions import Fraction as Q
from collections import Counter
from hashlib import sha256
import argparse,sys,json,os
H=Path(__file__).resolve().parent
sys.path.insert(0,str(H))
import patch159 as lower
import patch153 as old
from patch152 import SOURCES
from chord152 import (iv,A,I,span,check,meet,H as half,SCALE,r,j,V,W,k,norm,J,
                      add,mul,dot,sub,det,vertex)
from proof108 import constants108, S as OLD_UNIT
from trim60 import active_edges,drop_cost
from types import SimpleNamespace

ARC='local42/major57/sol74/spin127/advance133/arc222.json'
ARCHASH='6b341fbb44e1d6ddb01bc8385bcb9844d18670f19b7b3fc659ff601aebdeae65'
DEN=10**26
E=Q('.000270')
A0=Q('-.022')
A1=Q('.0096525')
# (rho,alpha) are in units of 1/1000000. Slopes use the same denominator.
PRICE=[(0,53000000),(194000,30900000),(236000,26350000),(292000,21950000),
       (356000,18490000),(414000,15920000),(455000,14620000),(785000,7420000),
       (990900,3277000),(997040,3177000)]
# (sin(angle)*10^4, true movement of the centre times 10^6).
BELT=[(68,250),(70,274),(80,302),(90,330),
       (100,358),(110,374),(120,389),(130,410),
       (140,425),(150,440),(160,455),(170,480),
       (185,500)]
FIXED={'-u','+u','+w','-w','+v','C','E','HUe','TeIe','GIc'}
NEW={'tilt','right','join','top','left'}
CANON=lambda x:json.dumps(x,ensure_ascii=True,separators=(',',':')).encode('ascii')

def stop():
    f=os.getenv('RESEARCH_GUARD_STOP_FILE')
    if f and Path(f).is_file():
        raise SystemExit(75)

def agenda():
    raw=(H.parent/ARC).read_bytes()
    check(sha256(raw).hexdigest()==ARCHASH,'arc file')
    m=json.loads(raw)
    check(m['status']=='PASS' and m['denominator']==10**8 and
          list(map(Q,m['step']))==[E,E],'arc status')
    data=m['prices']
    check([row[0] for row in data]==list(range(39,160)),'arc tiling')
    for i,L,R,H1,B1,J1,K1 in data:
        check(L==min(H1,B1,J1) and R==min(H1,B1,K1) and
              0<min(L,R)<=max(L,R)<=620000,'arc values')
    P=tuple((Q(s,1000000),Q(t,1000000)) for s,t in PRICE)
    joins=tuple((c-a)/(b-d) for (a,b),(c,d) in zip(P,P[1:]))
    check(len(joins)==9 and 0<joins[0] and joins[-1]<Q('.157') and
          all(x<y for x,y in zip(joins,joins[1:])),'crossing order')
    check(OLD_UNIT==SCALE,'units')
    a=iv(A)
    d=(a-r)/2+(1-(iv('.75')+r*a)*(iv('.75')+r*a)).root()
    def L0(t):
        return add(mul(-half,W),mul(t,k))
    n=tuple(I(z.l,z.h) for z in constants108()[0])
    meet(norm(n),1,'top normal')
    return SimpleNamespace(a=a,P=P,eps=iv(E)/(a+r/3),d=d,Y=L0(a+iv('.0007074')),
                    G=L0(d),n=n,t=J(n),joins=joins,prices=data)

def lift(M,x):
    check(0<=x<=Q('.080'),'left range')
    if x<Q('.0195'):
        return max((Q(z,10**6) for t,z in BELT if t<=10000*x),default=Q(0))
    j=min(159,int(2000*x))
    q=2000*x-j
    index,m,b=M.prices[j-39][:3]
    check(j==index and 0<=q<=1,'arc index')
    price=m*(1-q)+b*q
    if not q and j>39:
        price=max(price,M.prices[j-40][2])
    return Q(price,10**8)

def sincos(t):
    s=iv(t)
    return (1-s*s).root(),s

def use_right(M,c,s):
    # c*v+s*j, unit vector
    vals=[c*a+s*b for a,b in M.P]
    loss=iv(E)*I(min(z.l for z in vals),min(z.h for z in vals))
    return add(mul(c,V),mul(s,j)),1-c/2+M.a*s-loss

def plane(M,tag,t):
    check(type(t)is Q,'parameter')
    if tag=='tilt':
        check(t==0,'tilt parameter')
        return mul(-1,add(V,mul(M.eps,j))),half+M.eps*r/3
    if tag=='right':
        check(0<=t<=Q('.157'),'right range')
        return use_right(M,*sincos(t))
    if tag=='join':
        check(t in M.joins,'join parameter')
        c=iv(1)/iv(1+t*t).root()
        return use_right(M,c,c*t)
    if tag=='top':
        check(A0<=t<=A1,'top range')
        m=add(M.n,mul(iv(t),M.t))
        return m,iv(1+t*t).root()+dot(m,M.Y)
    check(tag=='left','new label')
    z=lift(M,t)
    c,s=sincos(t)
    m=add(mul(c,W),mul(s,k))
    return m,1+dot(m,M.G)-iv(t*z)

def rounded(m,b):
    # Whole unit square. The added unit in the last place is deliberate.
    p=[(v.l*DEN)//SCALE for v in m]
    excess=sum(v.h*DEN-w*SCALE for v,w in zip(m,p))
    c=(b.h*DEN+excess)//SCALE+1
    return [*p,c]

def inherited(kind):
    replace=lower.table()
    filename=H/(kind+'108.json')
    n,digest,_=SOURCES[kind]
    for i,(m,tag) in enumerate(old.before(filename,digest)):
        if i%1024==0:stop()
        if tag in FIXED:
            yield m,tag,i,0
        elif tag in replace:
            yield replace[tag],tag,i,0

def schedule(M,factor):
    yield 'tilt',Q(0)
    n=278*factor
    for i in range(1,n+1):
        yield 'right',Q(157*i,1000*n)
    for x in M.joins:
        yield 'join',x
    n=44*factor
    for i in range(n+1):
        yield 'top',A0+(A1-A0)*i/n
    yield 'left',Q('.0068')
    for i in range(1,160*factor+1):
        yield 'left',Q(i,2000*factor)

def generate(M,kind,factor):
    yield from inherited(kind)
    for i,(tag,x) in enumerate(schedule(M,factor)):
        if i%128==0:stop()
        yield rounded(*plane(M,tag,x)),tag,x.numerator,x.denominator

def shrink(rows,size):
    check(size<=len(rows)<=size+110,'small table')
    while len(rows)>size:
        normals=[r[0] for r in rows]
        viable=[i for i,q in enumerate(rows) if q[1] in ('right','top','left')]
        costs=[(drop_cost(normals,i),i) for i in viable]
        _,i=min(p for p in costs if p[0] is not None)
        rows.pop(i)
    return rows

def construct(M,kind,factor,thin):
    rows=active_edges(generate(M,kind,factor))
    if thin:
        rows=shrink(rows,499)
    check(rows[0][1]=='-u' and rows[-1][1]=='+w','seam')
    return rows

def exact(rows):
    S=old.Area()
    for m,tag,u,v in rows:
        S.add(m)
    l,h,p,q=S.close()
    check(l>0 and q-p<=len(rows),'integral')
    def fmt(v):
        return str(5*v//10**61)+'.'+str(5*v%10**61).zfill(61)
    return dict(count=S.count,integral=[fmt(p),fmt(q)],det=[l,h],det_unit=2*old.S,
                labels=dict(Counter(r[1] for r in rows)))

def fixed(kind):
    return {i:(m,tag) for m,tag,i,_ in inherited(kind)}

def make_table(kind,factor,summary,rows):
    header=dict(version=188,source=kind,level=factor,count=summary['count'])
    yield CANON(header)[:-1]+b',"lines":[\n'
    for i,row in enumerate(rows):
        yield CANON(row)+(b']}\n' if i==summary['count']-1 else b',\n')

def write(path,packets):
    check(path.parent==H and path.suffix=='.json' and (path.drive.upper()=='E:' or (os.name=='posix' and not path.drive and path.resolve().parent==H)),'path')
    with path.open('xb') as f:
        for packet in packets:
            f.write(packet)

def draft(kind,factor,thin=True,dest=None):
    M=agenda()
    rows=construct(M,kind,factor,thin)
    rec=exact(rows)
    if dest is not None:
        write(dest,make_table(kind,factor,rec,rows))
    return rec
