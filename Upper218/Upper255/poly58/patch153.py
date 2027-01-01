"""Constant-memory single-edge patch and independent dual area audit."""
from pathlib import Path
import argparse, hashlib, json, sys
H=Path(__file__).resolve().parent
sys.path.insert(0,str(H))
import fourth153 as M
from chord152 import check,vertex,show
from patch152 import SOURCES
from fractions import Fraction as Q

S=10**50
G=10**60
GOALS={'compact':'.844077976','dense':'.8440779723'}


def byteshash(p):
    h=hashlib.sha256()
    with p.open('rb') as f:
        for packet in iter(lambda:f.read(65536),b''):
            h.update(packet)
    return h.hexdigest()


def before(path,expected):
    # The old table uses JSON on a single line. Decode one record at a time.
    deco=json.JSONDecoder()
    h=hashlib.sha256()
    with path.open('rb') as f:
        raw=f.read(32768)
        h.update(raw)
        text=raw.decode('ascii')
        pat='"lines":['
        check(text.count(pat)==1,'missing input sequence')
        i=text.index(pat)+len(pat)
        while True:
            if len(text)-i<512:
                raw=f.read(32768)
                h.update(raw)
                text=text[i:]+raw.decode('ascii')
                i=0
            record,end=deco.raw_decode(text,i)
            check(end-i<500 and type(record)==list and len(record)==4,'label')
            m,tag,t,d=record
            check(type(tag)==str and type(t)==int and type(d)==int,'label')
            check(type(m)==list and len(m)==3 and all(type(x)==int for x in m),'plane')
            yield m,tag
            if text[end]==']':
                check(text[end:]==']}\n' and not f.read(1),'suffix')
                break
            check(text[end]==',','comma')
            i=end+1
    check(h.hexdigest()==expected,'old digest')


def header(digest,count):
    return ('{"version":153,"parent":"'+digest+'","count":'+str(count)+',"lines":[\n').encode('ascii')


def encoded(m,last):
    return (json.dumps(m,separators=(',',':'))+(']}\n' if last else ',\n')).encode('ascii')


def replace(m,tag):
    return M.line(M.iv(M.E0)) if tag=='UeTe' else m


def drop(n):
    return {1343,1344} if n==45178 else set()


def emit(src,dst,n,digest):
    check(byteshash(src)==digest,'old digest')
    with dst.open('xb') as f:
        f.write(header(digest,n-len(drop(n))))
        for i,(m,tag) in enumerate(before(src,digest)):
            if i not in drop(n):
                f.write(encoded(replace(m,tag),i==n-1))


def ceil(a,b):
    return -((-a)//b)


def demand(m):
    check(type(m)==list and len(m)==3 and all(type(x)==int for x in m),'integer')
    check(m[2]>0 and (m[0] or m[1]),'normal')


def green(a,p,c):
    # Integrate 2*x dy using p as the equation of the line, independently of vertex().
    A,B,C=p
    if A==0:
        return 0,0
    l0=A*a[1]-B*a[0]
    r0=A*c[1]-B*c[0]
    m0=A*a[2]-C*a[0]
    n0=A*c[2]-C*c[0]
    z=(2*C*l0*r0-B*(m0*r0+n0*l0))*(n0*l0-m0*r0)
    den=A*(l0*r0)**2
    if den<0:
        z,den=-z,-den
    check(den>0,'division')
    return z*G//den,ceil(z*G,den)


class Area:
    def __init__(self):
        self.first=[]
        self.last=[]
        self.lo=self.hi=self.gl=self.gh=0
        self.count=self.wraps=0

    def edge(self,a,p,c):
        x,y,z=vertex(a,p)
        u,v,w=vertex(p,c)
        d=x*v-y*u
        check(d>0,'edge')
        self.lo+=d*S//(z*w)
        self.hi+=ceil(d*S,z*w)
        gl,gh=green(a,p,c)
        self.gl+=gl
        self.gh+=gh
        if p[1]<0<=c[1]:
            self.wraps+=1

    def add(self,m):
        demand(m)
        if self.count<2:
            self.first.append(m)
        else:
            self.edge(*self.last,m)
        self.last=[*self.last[-1:],m]
        self.count+=1

    def close(self):
        check(self.count>=3,'length')
        self.edge(*self.last,self.first[0])
        self.edge(self.last[-1],*self.first)
        check(self.wraps==1,'winding')
        check(self.lo*G<=self.gh*S and self.hi*G>=self.gl*S,'disjoint area')
        return self.lo,self.hi,self.gl,self.gh


def results(old,new,threshold):
    a,b,c,d=old.close()
    e,f,g,h=new.close()
    check(a>f and c>h,'no gain')
    check(Q(f,2*S)<Q(threshold) and Q(h,2*G)<Q(threshold),'threshold')
    def fmt(v):
        return str(5*v//10**61)+'.'+str(5*v%10**61).zfill(61)
    return dict(determinant=[show(e),show(f)],integral=[fmt(g),fmt(h)],
                gain=[fmt(c-h),fmt(d-g)])


def verify(src,dst,n,digest,threshold):
    old,new=Area(),Area()
    classes={}
    edits=0
    deleted=[]
    prev=None
    with dst.open('rb') as f:
        check(f.readline(200)==header(digest,n-len(drop(n))),'header')
        for i,(m,tag) in enumerate(before(src,digest)):
            old.add(m)
            if i in drop(n):
                check(tag=='HUe','wrong cut')
                deleted.append(m)
                continue
            expected=replace(m,tag)
            if tag=='UeTe' and deleted:
                x,y,z=vertex(prev,expected)
                for a,b,c in deleted:
                    check(a*x+b*y<c*z and vertex(prev,[a,b,c])[2]>0 and vertex([a,b,c],expected)[2]>0,'redundancy')
            prev=expected
            edits+=int(tag=='UeTe')
            check(f.readline(512)==encoded(expected,i==n-1),'wrong plane')
            new.add(expected)
            k=M.rowcheck(expected)
            classes[k]=classes.get(k,0)+1
        check(not f.read(1),'trailing')
    check(edits==1 and n==old.count==new.count+len(deleted),'substitution')
    return dict(status='PASS',file=byteshash(dst),count=new.count,omitted=len(deleted),classes=classes,
                threshold=threshold,edits=edits,**results(old,new,threshold))

def controls():
    normals=[[2,0,1],[0,2,1],[-2,0,1],[0,-2,1]]
    def go(rows,delta=0):
        obj=Area()
        for x in rows:
            obj.add(x)
        obj.gl+=delta
        return obj.close()
    sample=go(normals)
    check(sample==(2*S,2*S,2*G,2*G),'unit square')
    sample=go([[3,4,5],[-4,3,5],[-3,-4,5],[4,-3,5]])
    check(sample[0]<=8*S<=sample[1] and sample[2]<=8*G<=sample[3],'rotated square')
    bad=[]
    for why,rows,delta in (
        ('length',normals[:2],0),
        ('normal order',normals[::-1],0),
        ('winding',normals*2,0),
        ('normal',[[0,0,1]]+normals,0),
        ('normal',[[3,4,-5]]+normals,0),
        ('integer',[[2,0.0,1]]+normals,0),
        ('integer',[[True,0,1]]+normals,0),
        ('normal order',normals[:1]+normals,0),
        ('edge',normals[:1]+[[1,1,1]]+normals[1:],0),
        ('edge',normals[:1]+[[1,1,2]]+normals[1:],0),
        ('disjoint area',normals,1)):
        try:
            go(rows,delta)
        except ValueError as ex:
            check(str(ex)==why,'incorrect rejection')
            bad.append(why)
        else:
            raise AssertionError('missed '+why)
    return bad


def run(kind,create=False):
    src=H/(kind+'108.json')
    dst=H/('tight153.json' if kind=='dense' else kind+'153.json')
    n,digest,_=SOURCES[kind]
    M.full()
    tests=controls()
    if create:
        emit(src,dst,n,digest)
    return dict(negative=tests,**verify(src,dst,n,digest,GOALS[kind]))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('kind',choices=list(GOALS))
    p.add_argument('--create',action='store_true')
    args=p.parse_args()
    print(json.dumps(run(args.kind,args.create),sort_keys=True))
