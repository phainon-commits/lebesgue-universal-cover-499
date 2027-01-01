"""Combine verified 217 placement and the 22 stronger singletons.
Use 217's real extra support, not its outward integer rounding.
"""
from fractions import Fraction as Q
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
from math import gcd
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import merge217 as parent
from merge217 import checked,need,unpack,stop,m

PIN='7d99144c096b4284ed98b8d925ed8f5554c92d0e202a38f3157e80d2d3dc9457'
MATRIX='72d1e37c2b133ee43c3960f7f4c193fe23dbf7ce10181ef09f2e3ebdf6f43997'
TAG='g218'
FIRST,LAST,CAP,UNIT=179,200,950000,10**8
INDICES=range(FIRST,LAST+1)
SMALL=Q('.0079815228')
BRANCH=Q('.1344')
K=m.K


def require_table(rows):
    need(type(rows) is dict and all(type(k) is int for k in rows)
         and sorted(rows)==list(INDICES),'domain 218')
    values=[]
    for i in INDICES:
        r=rows[i]
        need(type(r) is tuple and len(r)==5 and all(type(k) is int for k in r),'prices 218')
        z,reg,small,high,static=r
        need(0<z<=CAP,'cap 218')
        need(z==min(CAP,reg,small,high,static),'price minimum')
        values.append([i,*r])
    need(sha256(m.canonical(values)).hexdigest()==MATRIX,'four price columns')
    return values


def geometry(upper):
    path=upper/'supports.py'
    checked(path,m.base.SUPPORTS)
    spec=spec_from_file_location('independent218',path)
    s=module_from_spec(spec)
    spec.loader.exec_module(s)
    need(s.K==K and s.A==m.A and s.S==10**66,'grid 218')
    return s


def interpolate(s,prices,sharp,old=False):
    # Direct 2D determinants, in the unrotated frame; w,k have negative determinant.
    n,solution=s.solve()
    b,c=[s.I(*pair) for pair in solution['bounds']]
    U=s.meet(s.N(-b),s.L(s.D(c)))
    t=s.J(n)
    n0=s.plus(n,s.vec(s.iv('.008823'),t))
    n1=s.plus(n,s.vec(s.iv('.0134'),t))
    h0=s.length(n0)+s.dot(n0,s.L(s.a+s.iv('.0006681')))
    h1=h0+s.iv('.004577')*(s.dot(t,U)-s.iv('.006' if old else '.00659'))
    if not old:
        # The same exact expressions as (2) in ENDPOINT217, independently rounded.
        iv=s.I(*sharp['offset'])
        need(max(h1.l,iv.l)<=min(h1.h,iv.h)
             and [u.pair() for u in n1]==sharp['normal'],'matched endpoint')
    Da=s.D(s.a)

    def normal(i):
        l=s.iv(Q(i,2000))
        return s.plus(s.vec((1-l*l).root(),s.w),s.vec(l,s.k))

    def lower(i,j,anchor,v,b):
        need(i>=j,'endpoint order')
        u,q=normal(i),normal(j)
        den=s.cross(v,q)
        need(den.l>0,'cone denominator')
        A=s.cross(v,u)/den
        B=s.iv(0) if i==j else s.cross(u,q)/den
        need(A.l>0 and (i==j or B.l>0),'cone weights')
        H=A*(1+s.dot(q,s.L(anchor)))+B*b
        return (1+s.dot(u,s.L(Da))-H)/s.iv(Q(i,2000))

    target=[]
    for i in ([199] if old else INDICES):
        sta=lower(i,164,s.iv(BRANCH),n0,h0)
        mov=lower(i,FIRST,Da-s.iv(SMALL),n1,h1)
        cost=s.iv(Q(prices[i],UNIT))
        need(sta.l>=cost.h,'static interpolation')
        need(mov.l>=cost.h,'moving interpolation')
        target.append([i,sta.l-cost.h,mov.l-cost.h])
    return dict(denominator=s.S,static=min(target,key=lambda u:u[1])[:2],
                moving=min(([i,w] for i,_,w in target),key=lambda u:u[1]))


def direction(i):
    need(type(i) is int and i in INDICES,'index 218')
    return Q(i,2000)


def produce(i,z):
    l=direction(i)
    c=m.I(1-l*l).sqrt()
    h=1-c/2+l*(m.cap.D(m.I(m.A))-Q(z,UNIT))
    return m.row(TAG,l,-c/2+m.cap.r*l,m.cap.r*c+m.I(l/2),h)


def audit(s,row,prices):
    (a,b,c),tag,p,d=unpack(row)
    need(tag==TAG and d>0 and gcd(p,d)==1,'metadata 218')
    i,r=divmod(p*2000,d)
    need(r==0,'direction 218')
    l=s.iv(direction(i))
    n=s.plus(s.vec((1-l*l).root(),s.w),s.vec(l,s.k))
    h=1+s.dot(n,s.L(s.D(s.a)-s.iv(Q(prices[i],UNIT))))
    tol=sum((v-s.iv(Q(k,K))).mag() for v,k in zip(n,(a,b),strict=True))
    need(s.iv(Q(c,K)).l-h.h>=tol,'outward 218')
    need(row==produce(i,prices[i]),'identity 218')


class Proof(parent.Proof):
    version=218
    goal=Q('.844074164715792')

    def __init__(self,upper,mode):
        super().__init__(upper,mode)
        stop()
        path=m.base.CONTACT/'wide218.py'
        checked(path,PIN)
        import wide218 as w
        need(Path(w.__file__).resolve()==path and w.FIRST==FIRST and w.LAST==LAST
             and w.COST==CAP and w.K==UNIT,'module 218')
        need(parent.ANGLE==Q('.0134') and parent.PIVOT==Q('.00659'),'required support')
        details=w.conditional(upper,extended=True,detail=True)
        self.matrix=require_table(details)
        self.detail=details
        self.new={i:details[i][0] for i in INDICES}
        need(all(self.new[i]>self.prices[i] for i in INDICES),'strict gains')
        a=w.x.api(upper)
        M=a.model()
        credits=w.check_credit(a,M)
        branch=a.least(*credits)
        need((branch-a.iv(SMALL)).l>0,'base credit')
        self.s=geometry(upper)
        self.comparison=interpolate(self.s,self.new,self.sharp)
        self.extra=[produce(i,self.new[i]) for i in INDICES]
        for rec in self.extra:
            audit(self.s,rec,self.new)
        stop()

    def more(self):
        return super().more()+self.extra

    def check_row(self,row):
        if unpack(row)[1]==TAG:
            audit(self.s,row,self.new)
        else:
            super().check_row(row)

    def controls(self,doc,examples):
        return super().controls(doc,examples)+self.extra_controls()

    def extra_controls(self):
        rejected=[]
        i=199
        a,b,c=self.extra[i-FIRST][0]
        need(self.extra[i-FIRST][2:]==[199,2000],'mutation example')
        def replace_price(j,z):
            d=self.detail.copy()
            d[j]=(z,*d[j][1:])
            return require_table(d)
        def changed_last():
            d=self.detail.copy()
            d[i]=d[i][:-1]+(d[i][-1]+1,)
            return require_table(d)
        for why,fn in (
            ('domain 218',lambda:require_table({k:v for k,v in self.detail.items() if k!=FIRST})),
            ('price minimum',lambda:replace_price(i,self.new[i]+1)),
            ('cap 218',lambda:replace_price(i,CAP+1)),
            ('four price columns',changed_last),
            ('moving interpolation',lambda:interpolate(self.s,self.new,self.sharp,old=True)),
            ('outward 218',lambda:self.check_row([[a,b,c-5],TAG,199,2000])),
            ('identity 218',lambda:self.check_row([[a,b,c+1],TAG,199,2000])),
            ('metadata 218',lambda:self.check_row([[a,b,c],TAG,398,4000])),
            ('direction 218',lambda:self.check_row([[a,b,c],TAG,199,2001])),
            ('index 218',lambda:self.check_row([[a,b,c],TAG,101,1000])),
            ('left outward',lambda:self.check_row([[a,b,c],m.TAG_G,199,2000])),
        ):
            try:
                fn()
            except ValueError as ex:
                need(str(ex)==why,('wrong 218 refusal',why,str(ex)))
                rejected.append(why)
            else:
                raise ValueError(('accepted',why))
        return rejected

    def validate(self,doc):
        result=super().validate(doc)
        need(result['families'][TAG]>=1,'new support 218')
        result.update(wide=dict(rows=self.matrix,comparison=self.comparison,
                               tested=22,minimum=min(self.new.values()),
                               maximum=max(self.new.values())))
        return result


if __name__=='__main__':
    m.cli(Proof)
