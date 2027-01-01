"""Read a fixed list of witnesses once in order. One xz dictionary only.
Per-block results are resumable across runs with identical inputs and settings.
"""
from verify import *
import hashlib,collections
SRC=('audit.py','verify.py','blocks.py','bodies.py','engine.c',('engine.dll' if os.name=='nt' else 'engine.so'))
GOAL=83830184079
GUARD=839083
HEADER=struct.Struct('<IQQH'+'bbBI'*14)
def sha(path):
    with Path(path).open('rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()
def identify():
    a=hashlib.sha256()
    a.update(DIGEST.encode())
    for p in SRC:
        a.update(Path(p).read_bytes())
    return a.hexdigest()

def run(e,table,regs,i,goal,save):
    weak=0
    rec=table[i]
    counts=[0]*5
    e.bind(rec)
    hist=collections.Counter()
    minarea,mingain=2*Q,2*Q
    arg=arggain=-1
    order=0
    near=[]
    for box,buf in leaves(i,rec,regs,e,counts):
        b,g=e.check(box,buf,goal)
        if not b:
            order+=1
        else:
            if b<minarea:minarea,arg=b,counts[3]
            if g<mingain:mingain,arggain=g,counts[3]
            hist[min(GUARD-838300,(b*10**6)//(2*Q)-838300)]+=1
        if b*10**6<2*Q*GUARD:
            weak+=1
            save.write(HEADER.pack(counts[3],b,g,len(buf),*itertools.chain.from_iterable(box)))
            save.write(buf)
        if b*10**6<2*Q*838302 and len(near)<6:
            near.append([counts[3],b,g])
    check(counts[0]+1==sum(counts[1:4]))
    return dict(block=i,weak=weak,counts=counts,unresolved=order,minarea=minarea,arg=arg,mingain=mingain,arggain=arggain,
                hist=sorted(hist.items()),samples=near)

def stop():
    flag=os.environ.get('RESEARCH_GUARD_STOP_FILE')
    if flag and Path(flag).exists():raise SystemExit(75)

def batch(folder,ids=range(55),restart=False):
    pin()
    ident=identify()
    bd=Path(folder)
    bd.mkdir(exist_ok=True)
    check(bd.resolve().parent==Path.cwd().resolve())
    h,t=read_table()
    regions=partition(t)
    engine=Engine()
    totals=[0]*5; miss=0; smallest=2*Q; smallcap=2*Q
    dist=collections.Counter()
    for i in ids:
        stop()
        p=bd/f'block-{i:02}.json'
        pp=p.with_suffix('.bin')
        if not restart and p.exists():
            r=json.loads(p.read_text())
            check(r['block']==i and r['id']==ident and sha(pp)==r['trace'],'stale or mixed record')
        else:
            stamp=now()
            with pp.open('wb') as fout:
                r=run(engine,t,regions,i,2*Q*GUARD//10**6+1,fout)
            r.update(trace=sha(pp))
            r.update(id=ident,start=stamp,end=now())
            tmp=p.with_suffix('.tmp')
            tmp.write_text(json.dumps(r,sort_keys=True,indent=2)+'\n')
            tmp.replace(p)
        totals=[a+b for a,b in zip(totals,r['counts'])]
        miss+=r['unresolved']
        if r['minarea']<smallest: smallest=r['minarea']
        if r['mingain']<smallcap: smallcap=r['mingain']
        dist.update(dict(r['hist']))
        print(i,r['end'],r['counts'][3],r['unresolved'],int(r['minarea']*10**12//(2*Q)),r['hist'][:3],flush=True)
    check(list(ids)==list(range(55)),'only a complete ordered pass can certify')
    check(totals==[8488743,13906,365,8474527,32640918])
    check(miss==0 and smallest*10**11>GOAL*2*Q,'strict lower bound not proved')
    check(identify()==ident,'implementation changed during run')
    pin()
    result=dict(source=ident,inputs={p:sha(p) for p in SRC},cert=DIGEST,minimum=smallest,
                twice_denominator=2*Q,counts=totals,strict=GOAL,scale=10**11,unresolved=miss,
                blocks=[sha(bd/f'block-{i:02}.json') for i in ids])
    (bd/'audit.json').write_text(json.dumps(result,sort_keys=True,indent=2)+'\n')
    print('stats',totals,miss,smallest/(2*Q),smallcap/(2*Q),sorted(dist.items())[:24],flush=True)

if __name__=='__main__':
    if os.name=='nt' and Path(__file__).resolve().parent.name=='higher29':
        check(os.environ.get('RESEARCH_GUARD_STOP_FILE') and Path.cwd().drive.upper()=='E:')
    batch(sys.argv[1],restart='--fresh' in sys.argv)
