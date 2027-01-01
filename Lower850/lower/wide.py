"""Independent replay of simultaneous insertions. No proposal kernel is used."""
from seal import *
class ReplayMany(StrongReplay):
    def __init__(self,level):
        super().__init__(level)
        self.big=Extended('multi')
        self.big.kinds=collections.Counter()
    def sub(self,tree,box,src,i,k,depth=0):
        check(type(tree) is list and len(tree)>0 and depth<=60)
        if tree[0]=='T':
            check(len(tree)==3 and len(box)==14)
            self.big.bind(self.table[i])
            self.big.more(tree[1])
        if tree[0]=='B':
            check(len(box)==17 and len(tree)==2 and type(tree[1]) is str)
            data=bytes.fromhex(tree[1])
            check(0<len(data)<=45000)
            self.big.update(box)
            ok=self.big.lib.augmented(data,len(data),self.big.v,self.goal,self.big.out)
            check(ok==1,('bad augmented fan',i,k,ok))
            v=self.big.out[0]
            check(v>self.goal,('multi threshold',i,k,depth,v))
            if v<self.least:self.least=v;self.where=[i,k,depth]
            self.counts['W']+=1
            self.counts['seventh']+=1
            self.counts['simultaneous']+=1
            return
        super().sub(tree,box,src,i,k,depth)
def hashmany(folder):
    bundle=hashset(folder)
    for name in ['multi.c','multi.'+('dll' if os.name=='nt' else 'so'),'wide.py']:
        bundle['implementation'][name]=sha(name)
    return bundle
def seal_many(bd,folder,level):
    stamp=now()
    before=hashmany(folder)
    r=ReplayMany(level)
    f=io.StringIO()
    with contextlib.redirect_stdout(f):r.run(bd,folder)
    main=audited(bd)
    check(before==hashmany(folder),'changed files')
    result=json.loads(f.getvalue())
    check(r.least>r.goal)
    result.update(case_counts=dict(r.seen),minimum_uniform=r.goal+1,
        base=main['source'],inputs=before,domain=main['cert'],audit_digest=sha(bd/'audit.json'),
        start_utc=stamp,finish_utc=now())
    return result

def floor_bound(folder,patch,level):
    base=Path(folder)
    audited(base)
    high=GUARD*2*Q//10**6+1
    check((GUARD*2*Q)%10**6!=0 and 838300<level<=GUARD)
    pos=['screened_by_guard']
    retained=0
    for i in range(55):
        for k,b,g,box,data in readweak(base,i,GUARD):
            if b*10**6>=level*2*Q:
                retained+=1
                if b<high:high=b;pos=[i,k]
    result=seal_many(base,Path(patch),level)
    check(result['original_subthreshold']+retained==sum(json.loads((base/f'block-{i:02}.json').read_bytes())['weak'] for i in range(55)))
    u=min(high,result['min_patch'])
    check(u<=60462302178126687 and u>=result['minimum_uniform'])
    result.update(raw_min=high,raw_arg=pos,retained=retained,verified_numerator=u,strict_1e14=(10**14*u-1)//(2*Q))
    return result
if __name__=='__main__':
    print(json.dumps(floor_bound(sys.argv[1],sys.argv[2],int(sys.argv[3])),indent=2,sort_keys=True))
