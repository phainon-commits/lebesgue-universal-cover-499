"""Generate or independently check the combined right/left witness.

The positional argument points to the previously certified Upper255 tree.
Use --emit to serialize on stdout, --read FILE to skip construction altogether.
No file or state is modified. Lists of signed integers have no floating inputs.
"""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from math import gcd
from pathlib import Path
import argparse
import json
import os
import sys

HERE=Path(__file__).resolve().parent
CONTACT=HERE.parent/'contact214'
sys.path[:0]=[str(HERE),str(CONTACT)]
import shape213 as shape
import right213 as right
import reverse214 as rev
import contact214 as ext
from right213 import I,need
from shape213 import A, K, XEND, root

ARC=Path('local42/major57/sol74/spin127/advance133')
SUPPORTS='24e8e0358e31ddf0936ff82d9be8a6d024c081362e1bf373301035e62cf3948d'
ENTRY='b1f7a28d5a149b8d196440a06846299371e135cddc737bcd9a51f9ff0a0ca314'
ARC218='3010431dfb0801913052c6d8bfe418a3c398266f55d3c78c58004918cf927e26'
SOURCES={
    'compact':(499,320,shape.PARENT),
    'dense':(41249,16384,'6c9c489af4c8e6884d4c635d271afd6625f748fa4a476c4d1fe21529a5379f34')
}
LIMIT=Q(".844075216147391")
SINGLES=('+u','+w','-u','-w','+v','C','E','tilt','Balance108','UeTe')


def stop():
    tag=os.getenv('RESEARCH_GUARD_STOP_FILE')
    if tag and Path(tag).is_file():
        raise SystemExit(76)


def checked(file,pin):
    data=file.read_bytes()
    need(sha256(data).hexdigest()==pin,('source hash',file.name))
    return data


def key(row):
    return (tuple(row[0]),*row[1:])


def unpack(row):
    need(type(row) is list and len(row)==4,'row')
    coeff,tag,i,d=row
    ext.vec(coeff)
    need(type(coeff) is list and type(tag) is str and
         type(i) is type(d) is int and d>=0,'metadata')
    return row


def point_cap(i,z):
    need(type(i) is type(z) is int and 66<=i<=160,'point index')
    need(0<z<=min(610000,360000 if i<80 else 730000),'point cap')


def singletons(prices):
    # No substitution at a nearby coordinate, and no interpolation.
    for i,z in sorted(prices.items()):
        point_cap(i,z)
        y=Q(i,2000)
        co=I(1-y*y).sqrt()
        h=1-co/2+y*(right.D(I(A))-Q(z,10**8))
        yield shape.row('l213',y,-co/2+right.r*y,right.r*co+I(y/2),h)


def audit_left(row,prices):
    # Independent interval enclosures from rational square roots.
    (a,b,c),tag,i,d=row
    need(tag=='l213' and d>0 and gcd(i,d)==1,'left metadata')
    idx,rem=divmod(2000*i,d)
    need(rem==0 and idx in prices,'point direction')
    z=prices[idx]
    point_cap(idx,z)
    t=Q(i,d)
    l,h=root(Q(3,4))
    co,Co=root(1-t*t)
    X=((-Co/2+l*t),(-co/2+h*t))
    Y=(l*co+t/2,h*Co+t/2)
    dx=max(abs(u-Q(a,K)) for u in X)
    dy=max(abs(v-Q(b,K)) for v in Y)
    # D(a) decreases as r increases, positive r and a.
    Da=(A-l)/2+root(1-(Q(3,4)+l*A)**2)[1]
    need(Q(c,K)>=1-co/2+t*(Da-Q(z,10**8))+dx+dy,'point outward')


def compact_check(rows):
    V=[shape.intersect(rows[i-1][0],r[0]) for i,r in enumerate(rows)]
    for j,((a,b,c),*_) in enumerate(rows):
        if j%100==0:
            stop()
        need(all(a*x+b*y<=c*w for x,y,w in V),'box containment')
    return len(V)**2


def canonical(doc):
    return json.dumps(doc,separators=(',',':'),ensure_ascii=True).encode('ascii')


def unique(pairs):
    out=dict(pairs)
    need(len(out)==len(pairs),'duplicate field')
    return out


def parse_doc(doc,mode):
    need(type(doc) is dict and set(doc)=={'version','source','count','lines'},'header')
    need(type(doc['version']) is int and doc['version']==213 and doc['source']==mode,'version')
    rows=doc['lines']
    need(type(rows) is list and type(doc['count']) is int and
         len(rows)==doc['count'],'row count')
    return rows


class Proof:
    def __init__(self,upper,mode):
        self.mode=mode
        stop()
        self.right=right.verify()
        count,self.N,digest=SOURCES[mode]
        name=mode+'186.json'
        src=json.loads(checked(upper/'poly58'/name,digest))
        need(src['version']==186 and len(src['lines'])==count,'table identity')
        self.old=[v for v in src['lines'] if v[1] not in ('right','join')]
        need(len(self.old)==(215 if mode=='compact' else 14552),'retained')
        self.allowed={key(r) for r in self.old}
        stop()
        checked(upper/ARC/'arc218.py',ARC218)
        checked(upper/ARC/'entry215.py',ENTRY)
        checked(upper/'supports.py',SUPPORTS)
        spec=spec_from_file_location('sealed_supports',upper/'supports.py')
        support=module_from_spec(spec)
        spec.loader.exec_module(support)
        need(support.K==K and support.A==A,'parameter')
        self.exact,_=support.geometry()
        self.prices=rev.verify(upper)
        need(sorted(self.prices)==list(range(66,161)),'point domain')
        for i,z in self.prices.items():
            point_cap(i,z)
        stop()
        self.nodes=right.nodes()
        # Two support premises also checked when the final hull drops one.
        x=XEND
        cost=(1+I(x*x)).sqrt()-I('.5')+A*x-right.E*shape.value(x,self.nodes)
        anchor=shape.row('r213',x,I('.5')-right.r*x,right.r+I(x/2),cost)
        shape.audit_right(anchor,self.nodes)
        [tilt]=[v for v in self.old if v[1]=='tilt']
        need(self.exact(tilt)>0,'sealed tilt')
        self.n,self.t=anchor[0],tilt[0]

    def construct(self):
        stop()
        pool=self.old+list(shape.add_right(self.N))
        areas={}
        if self.mode=='compact':
            areas['right_only']=shape.summary(shape.polar_hull(pool))
        base=shape.polar_hull(pool+list(singletons(self.prices)))
        stop()
        areas['before_contact']=shape.summary(base)
        _,n,t=ext.where(base)
        need(n==self.n and t==self.t,'arc anchors')
        amended=ext.augment(base)
        ext.check(base,amended)
        rows=shape.polar_hull(amended)
        return dict(version=213,source=self.mode,count=len(rows),lines=rows),areas

    def check_row(self,row):
        coeff,tag,i,d=unpack(row)
        if tag=='l213':
            audit_left(row,self.prices)
        elif tag=='r213':
            need(d>0 and gcd(i,d)==1,'right metadata')
            shape.audit_right(row,self.nodes)
        elif tag==ext.TAG:
            need(i in ext.DEFAULT and d==ext.G,'turn angle')
            x,y,z=coeff
            a,b,_=self.n
            need(x==d*a-i*b and y==d*b+i*a,'turn vector')
            need(ext.permits(self.n,self.t,coeff),'turn support')
            need(z>1 and not ext.permits(self.n,self.t,[x,y,z-1]),'turn rounding')
        else:
            need(key(row) in self.allowed,'sealed row')
            need(self.exact(row)>0,'sealed support')

    def validate(self,doc):
        rows=parse_doc(doc,self.mode)
        example={}
        for i,row in enumerate(rows):
            if i%256==0:
                stop()
            self.check_row(row)
            example[row[1]]=row
        freq=Counter(v[1] for v in rows)
        need(all(freq[k]==1 for k in SINGLES),'singletons')
        need(all(freq[k] for k in ('r213','l213',ext.TAG,'HUe','GIc','TeIe','left','top')),
             'missing family')
        summary=shape.summary(rows)
        need(Q(summary['area_upper'])<LIMIT,'area goal')
        pairs=compact_check(rows) if self.mode=='compact' else 0
        stop()
        bad=self.controls(doc,example)
        return dict(status='PASS',source=self.mode,
                    digest_without_newline=sha256(canonical(doc)).hexdigest(),
                    families=freq,summary=summary,global_pairs=pairs,
                    prices=len(self.prices),anchors=2,
                    real_certificate=self.right,negative=bad)

    def controls(self,doc,examples):
        # Each adversarial example is read through the same audit entry.
        def edit(tag,field,value):
            row=json.loads(json.dumps(examples[tag]))
            if field=='down':
                row[0][2]-=value
            elif field=='vector':
                row[0][0]+=value
            else:
                row[field]=value
            return self.check_row(row)
        bad=[
            ('sealed row',lambda:edit('tilt','down',1)),
            ('sealed row',lambda:edit('left','vector',1)),
            ('outward',lambda:edit('r213','down',20)),
            ('point outward',lambda:edit('l213','down',20)),
            ('point direction',lambda:edit('l213',3,200003)),
            ('point cap',lambda:point_cap(79,360001)),
            ('point cap',lambda:point_cap(80,610001)),
            ('metadata',lambda:edit('l213',2,True)),
            ('turn support',lambda:edit(ext.TAG,'down',1)),
            ('turn rounding',lambda:edit(ext.TAG,'down',-1)),
            ('turn vector',lambda:edit(ext.TAG,'vector',1)),
            ('turn angle',lambda:edit(ext.TAG,2,0)),
            ('row count',lambda:parse_doc(dict(doc,count=True),self.mode)),
            ('duplicate field',lambda:unique([('a',1),('a',2)])),
            ('angular order',lambda:shape.validate(doc['lines'][::-1])),
        ]
        rejected=[]
        for key0,fn in bad:
            try:
                fn()
            except ValueError as err:
                need(str(err)==key0,('wrong rejection',key0,str(err)))
                rejected.append(key0)
            else:
                raise ValueError(('accepted',key0))
        return rejected


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('upper',type=Path)
    ap.add_argument('mode',choices=tuple(SOURCES))
    options=ap.add_mutually_exclusive_group()
    options.add_argument('--emit',action='store_true')
    options.add_argument('--read',type=Path)
    opt=ap.parse_args()
    p=Proof(opt.upper.resolve(),opt.mode)
    if opt.read:
        doc=json.loads(opt.read.read_bytes(),object_pairs_hook=unique)
        stages={}
    else:
        doc,stages=p.construct()
    result=p.validate(doc)
    if opt.emit:
        sys.stdout.buffer.write(canonical(doc)+b'\n')
    else:
        print(json.dumps(dict(result,intermediate=stages),indent=2,sort_keys=True))


if __name__=='__main__':
    main()
