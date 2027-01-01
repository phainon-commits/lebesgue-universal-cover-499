"""Optional duplicate trial. The added box is exactly the interval of slot 4 or 5."""
from wide import *
class ReplayTwin(ReplayMany):
    def __init__(self,level):
        super().__init__(level)
        self.twins=collections.Counter()
    def sub(self,tree,box,src,i,k,depth=0):
        check(type(tree) is list and len(tree)>0 and depth<=60)
        if tree[0]!='U':
            return super().sub(tree,box,src,i,k,depth)
        check(len(tree)==3 and len(box)==14)
        s=tree[1]
        check(type(s) is int and s in (4,5))
        rec=self.table[i]
        idx=rec[s-1]+4
        self.big.bind(rec)
        self.big.more(idx)
        self.seven.bind(rec)
        self.seven.more(idx)
        self.twins[idx]+=1
        self.seen[idx]+=1
        j=3*s-4
        self.sub(tree[2],box+box[j:j+3],src,i,k,depth+1)

def hashtwin(folder):
    bundle=hashmany(folder)
    bundle['implementation']['twin.py']=sha('twin.py')
    return bundle
def seal_twin(bd,folder,level):
    stamp=now()
    before=hashtwin(folder)
    r=ReplayTwin(level)
    f=io.StringIO()
    with contextlib.redirect_stdout(f):r.run(bd,folder)
    main=audited(bd)
    check(before==hashtwin(folder),'changed files')
    result=json.loads(f.getvalue())
    check(r.least>r.goal)
    result.update(case_counts=dict(r.seen),twin_counts=dict(r.twins),minimum_uniform=r.goal+1,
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
    result=seal_twin(base,Path(patch),level)
    check(result['original_subthreshold']+retained==sum(json.loads((base/f'block-{i:02}.json').read_bytes())['weak'] for i in range(55)))
    u=min(high,result['min_patch'])
    check(u<=60462302178126687 and u>=result['minimum_uniform'])
    result.update(raw_min=high,raw_arg=pos,retained=retained,verified_numerator=u,strict_1e14=(10**14*u-1)//(2*Q))
    return result
if __name__=='__main__':
    print(json.dumps(floor_bound(sys.argv[1],sys.argv[2],int(sys.argv[3])),indent=2,sort_keys=True))
