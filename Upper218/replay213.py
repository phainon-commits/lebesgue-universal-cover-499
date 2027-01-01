"""Read-only replay for both new universal-cover certificates."""
from pathlib import Path, PurePosixPath
from hashlib import sha256
from fractions import Fraction
import sys, os, json, subprocess, argparse, gc

ROOT=Path(__file__).resolve().parent
UP=ROOT/'Upper255'
T=UP/'terra213'
MAN='MANIFEST.sha256'
SOURCE='6fb2a70bf34d5aa3014a96ba43d831cda497570fabd9ba36cf3b2753e9f5f29f'
DENSE='6c9c489af4c8e6884d4c635d271afd6625f748fa4a476c4d1fe21529a5379f34'
CASES={
    'compact':('joined213.json',700,339,'.844074631941762',
        '91a0942cc0369db8d41bb2d15cc5063c46ba59c0493e6baae597bd2ee3daf466'),
    'dense':('dense213.json',30718,16403,'.844074629063381',
        '252ec18ca2c17471440df56b3b6fb44d10a701166031b83d13cd5c302a0c81bd')
}
PY=[sys.executable,'-B','-I','-S','-W','error','-X','utf8','-u']


def need(ok,msg):
    if not ok:
        raise ValueError(msg)


def stop():
    flag=os.getenv('RESEARCH_GUARD_STOP_FILE')
    if flag and Path(flag).exists():
        raise SystemExit(76)


def checked(file,pin):
    stop()
    blob=file.read_bytes()
    need(sha256(blob).hexdigest()==pin,('sha256',file.name))
    return blob


def entries(blob):
    out={}
    for line in blob.decode('utf-8').splitlines():
        pin,sep,name=line.partition('  ')
        need(sep and len(pin)==64 and all(c in '0123456789abcdef' for c in pin),'digest')
        p=PurePosixPath(name)
        need(name and str(p)==name and p.parts and not p.is_absolute()
             and '..' not in p.parts and '\\' not in name and ':' not in name
             and name not in out and name!=MAN,'manifest names')
        out[name]=pin
    return out


def integrity():
    book=entries((ROOT/MAN).read_bytes())
    parent=entries(checked(UP/MAN,SOURCE))
    need(len(parent)==121 and book['Upper255/'+MAN]==SOURCE,'parent')
    for key,pin in parent.items():
        need(book['Upper255/'+key]==pin,('parent file',key))
    need(book['Upper255/poly58/dense186.json']==DENSE,'parent dense')
    for name,*_,pin in CASES.values():
        need(book['Upper255/terra213/'+name]==pin,'new table')
    for key,pin in book.items():
        path=(ROOT/key).resolve(strict=True)
        need(path.is_relative_to(ROOT),'file outside package')
        checked(path,pin)
    print('PACKAGE PASS',len(book),'PARENT MANIFEST PASS',len(parent),flush=True)




def independent(A):
    # Check orientations, intersections with retained lines, and a third area sum.
    L=[tuple(r[0]) for r in A['lines']]
    n=len(L)
    if not (n==A['count']>2 and all(c>0 for x,y,c in L)): raise ValueError('count')
    V=[]
    w=0
    for i,(a,b,c) in enumerate(L):
        u,v,p=L[i-1]
        det=u*b-v*a
        if det<=0:raise ValueError('ordering')
        if v<=0<b:w+=1
        V.append((p*b-c*v,u*c-p*a,det))
    if w!=1:raise ValueError('rotation count')
    q=10**73
    lo=hi=0
    for i,(x,y,z) in enumerate(V):
        a,b,c=L[i]
        X,Y,Z=V[(i+1)%n]
        if a*x+b*y!=z*c or a*X+b*Y!=Z*c or x*Y<=y*X: raise ValueError('facets')
        # Integral of -y dx uses the exact endpoint ordinates of each edge.
        num=(x*Z-z*X)*(y*Z+z*Y)*q
        den=2*(z*Z)**2
        lo+=num//den
        hi-=-num//den
        if i%128==0:stop()
    return Fraction(lo,q),Fraction(hi,q)



def audit(t,mode,rebuild):
    name,n,nright,ceiling,pin=CASES[mode]
    proof=t.Proof(UP,mode)
    data=json.loads(checked(T/name,pin),object_pairs_hook=t.unique)
    out=proof.validate(data)
    lo,hi=independent(data)
    s=out['summary']
    need(out['status']=='PASS' and s['rows']==n and s['right']==nright
         and s['left']==76 and out['families']['extend214']==119,'facet counts')
    need(Fraction(s['area_lower'])<=lo<=hi<=Fraction(s['area_upper'])<Fraction(ceiling),'area')
    need(out['prices']==95 and out['anchors']==2 and len(out['negative'])==15
         and len(out['real_certificate']['rejected'])==10,'controls')
    if mode=='compact':
        need(out['global_pairs']==490000,'global containment')
        need(dict(out,intermediate={})==json.loads((T/'audit213.json').read_bytes()),'readback')
    if rebuild:
        stop()
        result,stages=proof.construct()
        need(t.canonical(result)==t.canonical(data),'regeneration')
        if mode=='compact':
            need(dict(out,intermediate=stages)==json.loads((T/'build213.json').read_bytes()),
                 'compact stages')
    print(json.dumps(dict(mode=mode,status='PASS',rebuilt=rebuild,sha256=pin,area=s,
                         third=[str(lo),str(hi)],pairs=out['global_pairs'],
                         price_rejections=10,table_rejections=15),sort_keys=True),flush=True)
    return lo,hi


def main():
    need(sys.version_info>=(3,11) and sys.flags.isolated and sys.flags.no_site
         and sys.dont_write_bytecode,'run Python 3.11+ with -B -I -S')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rebuild',action='store_true',help='also regenerate the two tables')
    parser.add_argument('--parents',action='store_true',help='also run all five original stages')
    args=parser.parse_args()
    integrity()
    if args.parents:
        for phase in ('parents','fixed','adaptive','compact','dense'):
            stop()
            subprocess.run(PY+['verify.py',phase],cwd=UP,check=True)
        integrity()
    sys.path.insert(0,str(T))
    import merge213 as t
    a,_=audit(t,'compact',args.rebuild)
    gc.collect()
    _,b=audit(t,'dense',args.rebuild)
    need(a>b,'dense improvement')
    print('REPLAY PASS','parents_recomputed='+str(args.parents),
          'regenerated='+str(args.rebuild),flush=True)


if __name__=='__main__':
    main()
