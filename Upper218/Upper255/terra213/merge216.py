"""Check the 27-knot right profile and 135 left singletons.
Pass the sealed Upper255 directory and compact or dense. In --read mode
no half-plane intersection or polygon optimization is performed.
"""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from math import gcd
from pathlib import Path
import argparse
import json
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import merge213 as base
import cap216 as cap
import extra214 as ex
from merge213 import checked, need, stop, unique, unpack, canonical
from shape213 import row, XEND, A, K, I, root, intersect, polar_hull, summary

ARC=base.ARC
R=Path("uw28/right74/right90")
EXTRA="90e13a44723cdcc1b0c9a92582ab8d4f0fb6196e11591e3e026819fae8545038"
JOINT="f1a76bb4379afa3e9b6c631e9f3f13302fd32376701d7108c01504552575af53"
TAG_R="r216"
TAG_G="g216"


def price(i,z):
    need(type(i) is type(z) is int and 66<=i<=200,'index')
    cap0=360000 if i<80 else 610000 if i<150 else 800000
    need(0<z<=cap0,'price')


def left_lines(prices):
    for i,z in sorted(prices.items()):
        price(i,z)
        l=Q(i,2000)
        co=I(1-l*l).sqrt()
        h=1-co/2+l*(cap.D(I(A))-Q(z,10**8))
        yield row(TAG_G,l,-co/2+cap.r*l,cap.r*co+I(l/2),h)


def right_lines(N,knots):
    need(type(N) is int and 1<=N<=50000,'resolution')
    grid={x for x,*_ in knots if 0<x<XEND}
    grid.update(XEND*i/N for i in range(1,N+1))
    for x in sorted(grid):
        p=base.shape.value(x,knots)
        h=(1+I(x*x)).sqrt()-I('.5')+A*x-cap.E*p
        yield row(TAG_R,x,I('.5')-cap.r*x,cap.r+I(x/2),h)


def check_left(rec,prices):
    (a,b,c),tag,i,d=rec
    need(tag==TAG_G and d>0 and gcd(i,d)==1,'left metadata')
    index,rem=divmod(2000*i,d)
    need(rem==0 and index in prices,'exact direction')
    z=prices[index]
    price(index,z)
    l=Q(i,d)
    r0,r1=root(Q(3,4))
    co,Co=root(1-l*l)
    dx=max(abs(-co/2+r1*l-Q(a,K)),abs(-Co/2+r0*l-Q(a,K)))
    dy=max(abs(r0*co+l/2-Q(b,K)),abs(r1*Co+l/2-Q(b,K)))
    D_hi=(A-r0)/2+root(1-(Q(3,4)+r0*A)**2)[1]
    need(Q(c,K)>=1-co/2+l*(D_hi-Q(z,10**8))+dx+dy,'left outward')


class Proof(base.Proof):
    version=216
    goal=Q(".844074257847725")

    def __init__(self,upper,mode):
        super().__init__(upper,mode)
        self.right=cap.verify()
        self.nodes=cap.nodes()
        # With the changed price profile, independently justify the premise of
        # the old contact construction even when it is absent from the hull.
        base.shape.audit_right([self.n,'r213',XEND.numerator,XEND.denominator],self.nodes)
        checked(HERE.parent/'contact214'/'extra214.py',EXTRA)
        checked(upper/R/'joint255.py',JOINT)
        extra=ex.verify(upper)
        need(sorted(extra)==list(range(150,201)),'extra domain')
        for i,z in extra.items():
            price(i,z)
            self.prices[i]=max(z,self.prices.get(i,0))
        need(sorted(self.prices)==list(range(66,201)),'price domain')
        stop()

    def more(self):
        return []

    def construct(self):
        pool=self.old+list(right_lines(self.N,self.nodes))+list(left_lines(self.prices))
        pool.extend([[base.ext.derive(self.n,self.t,k),base.ext.TAG,k,base.ext.G]
                     for k in base.ext.DEFAULT])
        stop()
        pool.extend(self.more())
        lines=polar_hull(pool)
        return dict(version=self.version,source=self.mode,count=len(lines),lines=lines)

    def check_row(self,rec):
        coeff,tag,i,d=unpack(rec)
        if tag==TAG_G:
            check_left(rec,self.prices)
        elif tag==TAG_R:
            need(d>0 and gcd(i,d)==1,'right metadata')
            base.shape.audit_right([coeff,'r213',i,d],self.nodes)
        else:
            need(tag not in ('l213','r213'),'wrong family')
            super().check_row(rec)

    def parse(self,doc):
        need(type(doc) is dict and set(doc)=={'version','source','count','lines'},'header')
        need(type(doc['version']) is int and doc['version']==self.version
             and doc['source']==self.mode,'version')
        lines=doc['lines']
        need(type(lines) is list and type(doc['count']) is int and len(lines)==doc['count'],
             'row count')
        return lines

    def controls(self,doc,examples):
        def edit(tag,col,v):
            rec=json.loads(json.dumps(examples[tag]))
            if col=='down':
                rec[0][2]-=v
            elif col=='change':
                rec[0][0]+=v
            else:
                rec[col]=v
            return self.check_row(rec)
        tag=base.ext.TAG
        bad=[
            ('sealed row',lambda:edit('C','down',1)),
            ('sealed row',lambda:edit('top','change',1)),
            ('outward',lambda:edit(TAG_R,'down',20)),
            ('left outward',lambda:edit(TAG_G,'down',20)),
            ('exact direction',lambda:edit(TAG_G,3,200003)),
            ('wrong family',lambda:edit(TAG_R,1,'r213')),
            ('wrong family',lambda:edit(TAG_G,1,'l213')),
            ('price',lambda:price(79,360001)),
            ('price',lambda:price(149,610001)),
            ('price',lambda:price(150,800001)),
            ('index',lambda:price(201,1)),
            ('metadata',lambda:edit(TAG_G,2,True)),
            ('turn support',lambda:edit(tag,'down',1)),
            ('turn rounding',lambda:edit(tag,'down',-1)),
            ('turn vector',lambda:edit(tag,'change',1)),
            ('turn angle',lambda:edit(tag,2,0)),
            ('version',lambda:self.parse(dict(doc,version=213))),
            ('row count',lambda:self.parse(dict(doc,count=True))),
            ('duplicate field',lambda:unique([('a',1),('a',2)])),
            ('angular order',lambda:base.shape.validate(doc['lines'][::-1])),
        ]

        rejected=[]
        for why,fn in bad:
            try:
                fn()
            except ValueError as err:
                need(str(err)==why,('wrong rejection',why,str(err)))
                rejected.append(why)
            else:
                raise ValueError(('accepted',why))
        return rejected

    def validate(self,doc):
        lines=self.parse(doc)
        examples={}
        for i,rec in enumerate(lines):
            if i%128==0:
                stop()
            self.check_row(rec)
            examples[rec[1]]=rec
        counts=Counter(rec[1] for rec in lines)
        need(all(counts[k]==1 for k in base.SINGLES),'main')
        need(all(counts[k] for k in (TAG_R,TAG_G,base.ext.TAG,'HUe','GIc','TeIe','left','top')),
             'family')
        lo,hi=base.shape.validate(lines)
        need(Q(hi,base.shape.AREA)<self.goal,'price objective')
        checked_pairs=base.compact_check(lines) if self.mode=='compact' else 0
        return dict(status='PASS',version=self.version,mode=self.mode,rows=len(lines),
                    families=counts,prices=len(self.prices),anchors=2,pairs=checked_pairs,
                    lower=base.shape.dec(lo),upper=base.shape.dec(hi),
                    digest_without_newline=sha256(canonical(doc)).hexdigest(),
                    core=self.right,negative=self.controls(doc,examples))


def cli(proof_type):
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('upper',type=Path)
    parser.add_argument('mode',choices=tuple(base.SOURCES))
    group=parser.add_mutually_exclusive_group()
    group.add_argument('--read',type=Path)
    group.add_argument('--emit',action='store_true')
    args=parser.parse_args()
    proof=proof_type(args.upper.resolve(),args.mode)
    doc=(json.loads(args.read.read_bytes(),object_pairs_hook=unique)
         if args.read else proof.construct())
    result=proof.validate(doc)
    if args.emit:
        sys.stdout.buffer.write(canonical(doc)+b'\n')
    else:
        print(json.dumps(result,sort_keys=True,indent=2))


if __name__=='__main__':
    cli(Proof)
