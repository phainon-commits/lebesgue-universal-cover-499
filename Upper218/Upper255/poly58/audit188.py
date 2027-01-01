"""Validate the e=.000270 witnesses against the actual coefficient tables."""
import json,sys,os
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
from collections import Counter
from math import gcd
from types import SimpleNamespace
H=Path(__file__).resolve().parent
sys.path.insert(0,str(H))
import joint188 as gen
from trim60 import (constants,iv,sq,half,r,u,v,w,j,k,dot,det,rot,mul,sub,
                    add,norm,neg,hi,zero,require,S,L,D,N)
from chord152 import check
from patch153 import demand,Area,before,SOURCES,G
sys.path.insert(0,str(H.parent/gen.ARC.rsplit('/',1)[0]))
sys.path.insert(0,str(H.parent/'uw28/right74/right90'))
import adjust,belt270,right270,arc222
from patch159 import table as extremes

K=10**26
STEP=Q('.000270')
GOALS={'compact':'.844075336492213','dense':'.844075336492213'}

def get_model():
    D0=constants(dict(angle='.0207',discount='.56',xi='.83'))
    n,a=D0['n'],D0['a']
    data=json.loads((H.parent/gen.ARC).read_bytes())
    check(data==json.loads(json.dumps(arc222.verify())),'ARC222 reconstruction')
    check(data['status']=='PASS' and data['denominator']==10**8 and
          list(map(Q,data['step']))==[STEP,STEP] and
          len(data['prices'])==121,'ARC222')
    P=[(Q(x),Q(y)) for x,y in adjust.adjusted(270,right270.PROFILE)]
    links=[(r0-a0)/(a1-r1) for (a0,a1),(r0,r1) in zip(P,P[1:])]
    B=[(Q(x),Q(z)) for x,z,*_ in belt270.ROWS]
    check(P==[(Q(x,10**6),Q(y,10**6)) for x,y in gen.PRICE],'right interface')
    check(B==[(Q(x,10**4),Q(y,10**6)) for x,y in gen.BELT],'belt interface')
    z=Q(right270.RESERVE)
    check(Q(right270.E)==STEP and z*STEP==Q('.0007074'),'right input')
    return SimpleNamespace(a=a,e=iv(STEP),n=n,tilt=iv(STEP)/(a+r/3),p=P,
            b=B,links=links,arc=data['prices'],G=D0['G'],axis=L(a+iv(STEP*z)))

def price(M,t):
    check(0<=t<=Q('.08'),'left range')
    if t<Q('.0195'):
        return next((val for x,val in reversed(M.b) if t>=x),Q(0))
    pts=[(t*2000)//1]
    if (2000*t).denominator==1:
        pts.append(pts[0]-1)
    options=[]
    for idx in pts:
        if 39<=idx<160:
            i,l,h,*_=M.arc[idx-39]
            check(i==idx and i<=2000*t<=i+1,'index')
            options.append((l*(i+1-2000*t)+h*(2000*t-i))/10**8)
    return max(options)

def theory(M,tag,t):
    if tag=='tilt':
        check(t==0,'tilt index')
        m=sub(neg(v),mul(M.tilt,j))
        return m,half+M.e-M.tilt*M.a
    if tag=='top':
        check(Q('-.022')<=t<=Q('.0096525'),'top range')
        m=add(M.n,mul(iv(t),rot(M.n)))
        return m,norm(m).root()+dot(m,M.axis)
    if tag=='left':
        cost=iv(price(M,t))
        ell=iv(t)
        m=add(mul(ell,k),mul((1-sq(ell)).root(),w))
        return m,1+dot(m,sub(M.G,mul(cost,k)))
    if tag=='right':
        check(0<=t<=Q('.157'),'right range')
        x=iv(t)/(1-sq(iv(t))).root()
    else:
        check(tag=='join' and t in M.links,'right join')
        x=iv(t)
    z=add(v,mul(x,j))
    m=mul(1/norm(z).root(),z)
    if tag=='join':check(dot(m,j).h<iv('.157').l,'right cap')
    centers=[sub(N(M.a-M.e*iv(s)),mul(M.e*iv(p),v)) for p,s in M.p]
    return m,1+hi(*(dot(m,C) for C in centers))

def compare(M,tag,t,row):
    n,h=theory(M,tag,t)
    slack=row[2]*S-h.h*K-sum(max(r0*S-z.l*K,z.h*K-r0*S) for r0,z in zip(row,n))
    check(slack>=0,'inward '+tag)
    return slack

def reference(kind):
    # Lower chord and extra support are both computed with the original e0.
    table=extremes()
    ref={}
    for i,(m,tag) in enumerate(before(H/(kind+'108.json'),SOURCES[kind][1])):
        if i%1024==0:gen.stop()
        if tag in ('+u','-u','+w','-w','+v','C','E','GIc','TeIe','HUe'):
            ref[i]=(m,tag)
        elif tag in ('UeTe','Balance108'):
            ref[i]=(table[tag],tag)
    return ref

def accept(M,ref,q):
    check(type(q) is list and len(q)==4,'record')
    m,tag,p,d=q
    demand(m)
    check(type(tag)is str and type(p)is type(d)is int and d>=0,'fields')
    if d==0:
        check(ref.get(p)==(m,tag),'parent')
        return None
    check(gcd(p,d)==1,'reduced')
    return compare(M,tag,Q(p,d),m)

def read(path,kind,mode=None):
    def decode(line):
        result=json.loads(line)
        check(gen.CANON(result)==line,'canonical')
        return result
    with path.open('rb') as f:
        first=f.readline(384)
        suffix=b',"lines":[\n'
        check(first.endswith(suffix),'header')
        z=decode(first[:-len(suffix)]+b'}')
        check(list(z)==['version','source','level','count'] and
                z['version']==188 and z['source']==kind and type(z['level'])is int and
                z['level']>0 and type(z['count'])is int and
                8<=z['count']<=200000,'source')
        for i in range(z['count']):
            tail=b',\n' if i+1<z['count'] else b']}\n'
            l=f.readline(384)
            check(l.endswith(tail),'line')
            yield decode(l[:-len(tail)])
        check(not f.read(1),'extra')

def finish(area,limit):
    lo,hi,u,v=area.close()
    check(Q(hi,2*gen.old.S)<limit and Q(v,2*G)<limit,'goal')
    return dict(lower=u,upper=v,scale=2*G,determinant=[lo,hi],unit=2*gen.old.S,
                rounded=str(5*v//10**61)+'.'+str(5*v%10**61).zfill(61))

def evaluate(M,ref,rows,limit,want=None):
    area=Area()
    slack={}
    labels=Counter()
    edge=None
    for i,row in enumerate(rows):
        if i%256==0:gen.stop()
        t=accept(M,ref,row)
        m,tag=row[:2]
        if t is not None:
            slack[tag]=min(slack.get(tag,t),t)
        if i==0:
            check(tag=='-u','origin index')
        edge=tag
        area.add(m)
        labels[tag]+=1
    check(edge=='+w','seam')
    check(all(labels[tag]==1 for tag in (
           '-u','+u','+w','-w','+v','tilt','C','E','UeTe','Balance108')),'corners')
    if want is not None:
        check(area.count==want,'count')
    return dict(count=area.count,labels=dict(labels),slack=slack,denominator=S*K,
                **finish(area,limit))

def controls(M,ref,rows):
    out=[]
    def deny(tag,fn):
        try:
            fn()
        except (ValueError,AssertionError) as ex:
            check(ex.args[0]==tag,(tag,ex.args))
            out.append(tag)
        else:
            raise ValueError(('accepted',tag))
    cases={q[1]:q for q in rows}
    def move(q,j,d):
        r=[q[0].copy(),*q[1:]]
        r[0][j]+=d
        return r
    for tag in ('right','left','top','tilt','join'):
        q=cases[tag]
        for j,d in ((0,14),(1,-14),(2,-12)):
            deny('inward '+tag,lambda:accept(M,ref,move(q,j,d)))
    for tag in ('C','UeTe','GIc','Balance108'):
        deny('parent',lambda:accept(M,ref,move(cases[tag],2,-1)))
    m,t,i,k=cases['right']
    deny('reduced',lambda:accept(M,ref,[m,t,2*i,2*k]))
    deny('fields',lambda:accept(M,ref,[m,t,False,k]))
    deny('integer',lambda:accept(M,ref,[[True,*m[1:]],t,i,k]))
    for k,q,tag in (('tilt','1','tilt index'),('right','.157001','right range'),
          ('top','-.02201','top range'),('top','.009652501','top range'),
          ('left','-.001','left range'),('left','.08001','left range'),
          ('join','.04','right join')):
        deny(tag,lambda:theory(M,k,Q(q)))
    deny('normal order',lambda:evaluate(M,ref,[rows[0],rows[2],rows[1]],Q(1)))
    deny('origin index',lambda:evaluate(M,ref,rows[1:],Q(1)))
    deny('count',lambda:evaluate(M,ref,rows,Q(1),498))
    area=Area()
    for row in rows:area.add(row[0])
    deny('goal',lambda:finish(area,Q(843,1000)))
    return out

def validate(path,kind,want=None):
    M=get_model()
    ref=reference(kind)
    limit=Q(GOALS[kind])
    rec=evaluate(M,ref,read(path,kind),limit,want)
    bad=controls(M,ref,list(read(path,kind))) if kind=='compact' else []
    return dict(status='PASS',limit=GOALS[kind],file=path.name,sha256=gen.old.byteshash(path),
                rejected=bad,**rec)
