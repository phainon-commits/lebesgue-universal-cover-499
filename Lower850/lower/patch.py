"""Check additional links, child boxes and rational multipliers on the frontier.
Run locally on the records produced by a fresh execution of audit.py.
"""
from audit import *
from trace import readweak
from project import project

def audited(bd):
    pin()
    main=json.loads((bd/'audit.json').read_text())
    check(main['source']==identify() and main['cert']==DIGEST and main['unresolved']==0)
    check(main['counts']==[8488743,13906,365,8474527,32640918])
    for i in range(55):
        p=bd/f'block-{i:02}.json'
        check(sha(p)==main['blocks'][i])
        r=json.loads(p.read_text())
        check(r['id']==main['source'] and sha(p.with_suffix('.bin'))==r['trace'])
    return main

def bisect_box(box,j):
    a,b=box.copy(),box.copy()
    a[j]=split(box[j],0)
    b[j]=split(box[j],1)
    return a,b

def patch_entry(line,k):
    cert=json.loads(line)
    check(type(cert) is list and len(cert)==2 and type(cert[0]) is int and cert[0]==k,
          'invalid patch key')
    return cert

class Replay:
    def __init__(self,level):
        check(type(level) is int and 838300<level<=GUARD and (2*Q*level)%10**6!=0)
        self.level=level
        self.goal=2*Q*level//10**6
        self.table=read_table()[1]
        self.regions=partition(self.table)
        self.e=Engine()
        self.counts=collections.Counter()
        self.least=2*Q
        self.where=None
        self.orig=0
    def sub(self,tree,box,src,i,k,depth=0):
        check(type(tree) is list and len(tree)>0 and depth<=60)
        op=tree[0]
        if op=='L':
            check(len(tree)==2)
            j=tree[1]
            check(type(j) is int and i<j<55 and included(endpoints(box[:8]),self.regions[j]),'bad patch link')
            self.counts['link']+=1
        elif op=='W' or op=='D':
            if op=='W':
                check(len(tree)==2)
                data=bytes.fromhex(tree[1])
            else:
                check(len(tree)==1)
                data=src
            v,g=self.e.check(box,data,self.goal)
            check(v>self.goal,('patch threshold',i,k,depth,v))
            if v<self.least:self.least=v;self.where=[i,k,depth]
            self.counts[op]+=1
        else:
            check(len(tree)==3 and type(op) is int and 0<=op<14,'bad patch split')
            self.counts['split']+=1
            a,b=bisect_box(box,op)
            self.sub(tree[1],a,src,i,k,depth+1)
            self.sub(tree[2],b,src,i,k,depth+1)

    def run(self,bd,folder):
        stamp=now()
        audited(bd)
        total=extra=0
        for i,rec in enumerate(self.table):
            self.e.bind(rec)
            fn=folder/f'f{i:02d}.jsonl'
            with fn.open('rb') as f:
                for k,b,g,box,buf in readweak(bd,i,self.level):
                    total+=1
                    j=project(box,self.regions,i)
                    if j>=0:
                        check(i<j<55 and included(endpoints(box[:8]),self.regions[j]))
                        self.counts['automatic']+=1
                        continue
                    extra+=1
                    cert=patch_entry(f.readline(),k)
                    self.sub(cert[1],box,buf,i,k)
                check(not f.read())
        check(total+self.counts['split']==sum(self.counts[k] for k in ['link','automatic','D','W']))
        print(json.dumps(dict(target=self.level,den=10**6,original_subthreshold=total,
            additional=extra,counts=self.counts,min_patch=self.least,twice_den=2*Q,
            where=self.where,start=stamp,end=now()),sort_keys=True,indent=2))
if __name__=='__main__':
    Replay(int(sys.argv[3])).run(Path(sys.argv[1]),Path(sys.argv[2]))
