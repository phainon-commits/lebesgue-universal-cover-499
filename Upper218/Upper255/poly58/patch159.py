"""Two replacement half-planes, integer redundancy and two independent area sums."""
import argparse,hashlib,json,sys
from pathlib import Path
from fractions import Fraction as Q
H=Path(__file__).resolve().parent
sys.path.insert(0,str(H))
import patch153 as P
import turn159 as R
from chord152 import iv,span,check,line,vertex,SCALE,A,base,J,dot,sub,norm

E='.0002946751037390184899'
FAMILY=159
E_TAG='Balance108'
GOALS={'compact':'.844077968','dense':'.844077964'}


def canonical(xs):
    return json.dumps(xs,separators=(',',':'),ensure_ascii=True).encode('ascii')


def rounding(rows,beta=R.SLOPE,delta=R.DEPTH):
    # Direct error comparison with the unnormalised real lines. No reuse of the floor rule.
    a=iv(A)
    G=base(a,iv(E),iv('.0529'))
    q=G['q']
    n=J(sub(G['U'],G['Te']))
    s=norm(n).root()
    for tag,m,b,scale in (
           ('UeTe',n,dot(n,G['Te']),s),
           (E_TAG,tuple(-x-iv(beta)*y for x,y in zip(q,J(q))),iv('.5')+iv(beta)*(a-iv(delta)),iv(1))):
        t=rows[tag]
        P.demand(t)
        z=t[2]*scale-10**26*b
        for i in range(2):
            w=t[i]*scale-10**26*m[i]
            z=z-iv(max(abs(w.l),abs(w.h)))/SCALE
        check(z.l>=0,'normal rounding '+tag)


def redundancy(last,new,dropped):
    x,y,z=vertex(last,new)
    for a,b,c in dropped:
        check(a*x+b*y<c*z,'loose cut')
        vertex(last,[a,b,c])
        vertex([a,b,c],new)


def table():
    rows={'UeTe':line(iv(E)),E_TAG:R.plane()}
    rounding(rows)
    return rows


def drop(n):
    return set(range(1340,1345)) if n==45178 else set()

def blocks(source,n,digest,old,new,skip,rows):
    head=dict(version=FAMILY,parent=digest,count=n-len(skip))
    yield canonical(head)[:-1]+b',"lines":[\n'
    omitted=[]
    seen=[]
    last=None
    for i,(m,tag) in enumerate(P.before(source,digest)):
        old.add(m)
        if i in skip:
            check(tag=='HUe','reduction label')
            omitted.append(m)
            continue
        if tag in rows:
            seen.append(tag)
            m=rows[tag]
        if omitted:
            check(tag=='UeTe' and len(omitted)==len(skip),'reduction order')
            redundancy(last,m,omitted)
            omitted=[]
        last=m
        new.add(m)
        yield P.encoded(m,i==n-1)
    check(seen==['UeTe',E_TAG],'patch labels')
    check(old.count==n and new.count==n-len(skip) and not omitted,'patch count')


def result(folder,kind,emit=False,limit=None):
    n,digest,_=P.SOURCES[kind]
    src=folder/(kind+'108.json')
    target=folder/(kind+str(FAMILY)+'.json')
    goal=GOALS[kind] if limit is None else limit
    skip=drop(n)
    rows=table()
    if emit:
        with target.open('xb') as f:
            for b in blocks(src,n,digest,P.Area(),P.Area(),skip,rows):
                f.write(b)
    before,after=P.Area(),P.Area()
    with target.open('rb') as f:
        for b in blocks(src,n,digest,before,after,skip,rows):
            check(f.readline(512)==b,'wrong row')
        check(not f.read(1),'tail')
    area=P.results(before,after,goal)
    lo,hi=map(Q,area['integral'])
    a,b=map(Q,area['determinant'])
    check(a<=lo<=hi<=b<Q(goal),'angle area')
    check(Q(area['gain'][0])>Q('.000000012'),'gain')
    return dict(status='PASS',threshold=goal,lines=after.count,source=digest,sha256=P.byteshash(target),
                omitted=sorted(skip),rows=rows,**area)

def controls():
    rows=table()
    labels=[]
    for tag in rows:
        new={**rows}
        a,b,c=rows[tag]
        new[tag]=[a,b,c-2]
        try:
            rounding(new)
        except ValueError as ex:
            check(str(ex)=='normal rounding '+tag,'wrong normal test')
            labels.append(tag)
        else:
            raise ValueError('undetected reduction')
    redundancy([1,0,1],[0,1,1],[[1,1,3]])
    for cut,msg in (([1,1,1],'loose cut'),([1,1,2],'loose cut'),([-1,1,2],'normal order'),([1,0,2],'normal order')):
        try:
            redundancy([1,0,1],[0,1,1],[cut])
        except ValueError as ex:
            check(str(ex)==msg,'wrong cone test')
            labels.append(msg)
        else:
            raise ValueError('undetected cone error')
    return labels+P.controls()


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('kind',choices=tuple(GOALS))
    ap.add_argument('--create',action='store_true')
    a=ap.parse_args()
    print(json.dumps(dict(rejected=controls(),**result(H,a.kind,a.create)),sort_keys=True))
