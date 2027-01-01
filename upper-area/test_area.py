"""Light checks of the translator and its policy, without running Lean.

Usage: python -B -I -S -W error -X utf8 -u test_area.py DATA GENERATED
GENERATED is the fresh, full output of emit_area.py (with or without --emit-only).
No writes. All negative cases pass through the production reader, summary or checker.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from emit_area import GRID, COLUMNS, checks, read_table, stats
from fractions import Fraction
from hashlib import sha256
import re,json

class Fake:
    def __init__(self,data):
        self.data=data
    def __truediv__(self,name):
        return self
    def read_bytes(self):
        return self.data

def must(p):
    if not p:
        raise RuntimeError("unexpected test value")

def reject(log,description,fn,*args):
    try:
        fn(*args)
    except ValueError:
        log.append(description)
        return
    raise RuntimeError("did not reject "+description)

def collection(output,which):
    aggregate=(output/'UpperArea.lean').read_text(encoding='utf8')
    parts=dict((path.stem[5].lower()+path.stem[6:],path) for path in
               output.glob('Upper'+which.capitalize()+'Part*.lean'))
    def labels(body,name,keys):
        definition=re.search('(?m)^def '+name+' : List Line := (.+)$',body).group(1)
        found=re.findall(which+r'Part[0-9]+(?:B[0-9]+)?',definition)
        must(found==sorted(keys))
        return found
    result=[]
    for part in labels(aggregate,which,parts):
        src=parts[part].read_text(encoding='utf8')
        triples=dict(re.findall(r'(?ms)^def (\w+B[0-9]+) : List Line := \[\n(.*?)\n\]',src))
        for leaf in labels(src,part,triples):
            for item in triples[leaf].splitlines():
                payload=re.fullmatch(r'\s*⟨([0-9,-]+)⟩,?',item).group(1)
                result.append(tuple(map(int,payload.split(','))))
    return result

def check(data,out):
    refused=[]
    counts={}
    for name,(file,n,goal,pin) in COLUMNS.items():
        exact=(data/file).read_bytes()
        must(sha256(exact).hexdigest()==pin)
        rows=read_table(data,name)
        must(collection(out,name)==rows)
        number,crossings,ticks=stats(rows,0,n)
        must((number,crossings)==(n,1) and Fraction(ticks,GRID)<Fraction(goal,10**20))
        # Independent homogeneous fan formula via Cramer's rule with exact rational
        # Cartesian coordinates, checking every contribution and the joint upward cost.
        def vertex(p,q):
            det=p[0]*q[1]-q[0]*p[1]
            return (Fraction(q[1]*p[2]-p[1]*q[2],det),
                    Fraction(p[0]*q[2]-q[0]*p[2],det))
        independent=0
        prev=vertex(rows[-1],rows[0])
        for i in range(n):
            now=vertex(rows[i],rows[(i+1)%n])
            area=(prev[0]*now[1]-prev[1]*now[0])/2
            must(area>0)
            independent+=(area*GRID).__floor__()+1
            prev=now
        must(independent==ticks)
        counts[name]=[number,ticks,goal*10**16-ticks]
        reject(refused,name+'-truncate',read_table,Fake(exact[:-1]),name)
        other='dense' if name=='compact' else 'compact'
        reject(refused,name+'-swap-files',read_table,Fake(exact),other)
    doc=json.loads((data/COLUMNS['compact'][0]).read_bytes())
    doc['lines'][0],doc['lines'][1]=doc['lines'][1],doc['lines'][0]
    reject(refused,'reorder',read_table,Fake(json.dumps(doc).encode()),'compact')
    doc['lines'][0],doc['lines'][1]=doc['lines'][1],doc['lines'][0]
    doc['lines'][0][0][0]+=1
    reject(refused,'one-unit',read_table,Fake(json.dumps(doc).encode()),'compact')
    square=[(2,0,1),(0,2,1),(-2,0,1),(0,-2,1)]
    must(stats(square,0,4)==(4,1,GRID+4))
    must(stats(square*2,0,8)==(8,2,2*GRID+8))
    reject(refused,'reverse',stats,square[::-1],0,4)
    reject(refused,'zero-normal',stats,[(0,0,1)]+square[1:],0,4)
    reject(refused,'parallel',stats,[square[1]]+square[1:],0,4)
    reject(refused,'origin-on-face',stats,[(2,0,0)]+square[1:],0,4)
    reject(refused,'empty-block',stats,square,1,1)
    reject(refused,'wrap-backwards',stats,square,-1,3)
    reject(refused,'past-end',stats,square,0,5)
    targets=['certify','compact_certificate','compact_lt','dense_certificate','dense_lt']
    text='\n'.join("'UpperArea."+t+"' depends on axioms: [propext, Classical.choice, Quot.sound]" for t in targets)
    checks(text,COLUMNS)
    checks(text.replace('depends on axioms: [propext, Classical.choice, Quot.sound]',
                        'does not depend on any axioms'),COLUMNS)
    reject(refused,'missing-conclusion',checks,text.rsplit('\n',1)[0],COLUMNS)
    reject(refused,'duplicate-conclusion',checks,text+'\n'+text,COLUMNS)
    for name in ['sorryAx','Lean.ofReduceBool','CustomAxiom']:
        reject(refused,name,checks,text.replace('propext',name,1),COLUMNS)
    print(json.dumps(dict(counts=counts,rejections=refused,n=len(refused)),indent=2))

if __name__=='__main__':
    check(*map(Path,sys.argv[1:]))
