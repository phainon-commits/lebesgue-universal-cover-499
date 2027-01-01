"""Generate Lean sources from the published integer half-planes.

Python only proposes block boundaries and integer subtotals. Theorems in each
block recompute every predicate and every subtotal by kernel reduction.
Usage: python -B -I -S -W error -X utf8 -u emit_area.py DATA NEW_DIRECTORY
For a source-only run add --emit-only. Choose --compact for a smaller CI run.
"""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction
from argparse import ArgumentParser
import re,sys,subprocess,os,json,time

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
from smoke_area import CORE, setup, env_for

GRID=10**36
DEN=10**20
COLUMNS={
    'compact':('joined218.json',746,84407416471579134975,
               '6dff0a282d9aa13a2b35da31df8ca91b235da44438c0f4de895bf73a146d5e45'),
    'dense':('dense218.json',30764,84407416185983639547,
             '7a247ea2329fffe32a665b8c007841b180a16297477578edcadacff2309ab7cd'),
}
CHUNK=64
GROUP=16
POLICY={'propext','Quot.sound','Classical.choice'}

def need(cond,msg):
    if not cond:
        raise ValueError(msg)

def h(data):
    return sha256(data).hexdigest()

def stop():
    p=os.environ.get('RESEARCH_GUARD_STOP_FILE')
    if p and Path(p).is_file():
        raise SystemExit(75)

def read_table(source,which):
    filename,n,_,pin=COLUMNS[which]
    data=(source/filename).read_bytes()
    need(h(data)==pin,('wrong table digest',filename))
    doc=json.loads(data)
    need(set(doc)=={'version','source','count','lines'} and doc['version']==218
         and doc['source']==which and doc['count']==len(doc['lines'])==n,
         'wrong header or length')
    rows=[]
    for row in doc['lines']:
        need(type(row) is list and len(row)==4 and type(row[0]) is list
             and len(row[0])==3 and all(type(v) is int for v in row[0])
             and type(row[1]) is str and all(type(v) is int for v in row[2:]),
             'malformed row')
        rows.append(tuple(row[0]))
    print('INPUT',which,n,pin,flush=True)
    return rows

def point(h,k):
    a,b,c=h
    u,v,w=k
    return (c*v-w*b,a*w-u*c,a*v-u*b)

def stats(rows,lo,hi):
    """Candidate integer summaries, never axioms. Each one is checked in Lean."""
    need(0<=lo<hi<=len(rows) and len(rows)>=3,'indices')
    wind=total=0
    for i in range(lo,hi):
        a,b,c=rows[i-2],rows[i-1],rows[i]
        x,y,d=point(a,b)
        u,v,e=point(b,c)
        num=x*v-y*u
        need(b[2]>0 and d>0 and e>0 and num>0,('invalid triple',i))
        total+=num*GRID//(2*d*e)+1
        wind+=int(b[1]<=0<c[1])
    return hi-lo,wind,total

def row(r):
    return '⟨'+','.join(map(str,r))+'⟩'

def win(rows,i):
    return '⟨'+row(rows[i-2])+','+row(rows[i-1])+'⟩'

def balanced(items,fmt):
    if len(items)==1:
        return items[0]
    mid=len(items)//2
    return fmt.format(balanced(items[:mid],fmt),balanced(items[mid:],fmt))

def opening(names):
    return '\n'.join('import '+s for s in names)+'''

namespace UpperArea
set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

'''

def statement(rows,name,lo,hi,expr,proof):
    n,w,k=stats(rows,lo,hi)
    start=win(rows,lo)
    end=win(rows,hi)
    return f"""def {name} : List Line := {expr}
theorem {name}_scan : scan {start} {name} =
    ⟨{end}, {n}, {w}, {k}, true⟩ :=
  {proof}

"""

def aggregate(rows,name,lo,hi,labels):
    return statement(rows,name,lo,hi,balanced(labels,'({} ++ {})'),
                     balanced([s+'_scan' for s in labels],'(glue {} {})'))

def save(dest,module,src):
    data=src.encode()
    with (dest/(module+'.lean')).open('xb') as f:
        f.write(data)

def emit_groups(dest,which,rows):
    groups=[]
    labels=[]
    echoed=[]
    for g,lo in enumerate(range(0,len(rows),GROUP*CHUNK)):
        stop()
        hi=min(lo+GROUP*CHUNK,len(rows))
        name=which+'Part'+str(g).zfill(3)
        module='Upper'+name[0].upper()+name[1:]
        labels.append(name)
        groups.append(module)
        src=opening(['UpperAreaProof'])
        pieces=[]
        for j,m in enumerate(range(lo,hi,CHUNK)):
            n=min(m+CHUNK,hi)
            label=name+'B'+str(j).zfill(2)
            pieces.append(label)
            values='[\n  '+',\n  '.join(map(row,rows[m:n]))+'\n]'
            src+=statement(rows,label,m,n,values,'by decide +kernel')
        src+=aggregate(rows,name,lo,hi,pieces)
        src+='end UpperArea\n'
        save(dest,module,src)
        # Read the actual half-plane literals back, independently of 'stats'.
        raw=(dest/(module+'.lean')).read_text('utf-8')
        echoed.extend(tuple(map(int,t)) for t in
                      re.findall(r'(?m)^  ⟨(-?[0-9]+),(-?[0-9]+),(-?[0-9]+)⟩,?$',raw))
    need(rows==echoed,('literal readback',which))
    return groups,labels

def conclusion(which,rows,labels):
    _,n,bound,_=COLUMNS[which]
    size,turns,k=stats(rows,0,n)
    need((size,turns)==(n,1) and k*DEN<bound*GRID,'target check')
    print('CANDIDATE',which,'count',n,'cost',k,'grid',GRID,'slack units',
          bound*(GRID//DEN)-k,flush=True)
    goal=f'({bound} : Rat) / {DEN}'
    return aggregate(rows,which,0,n,labels)+f"""theorem {which}_certificate :
    {which}.length = {n} ∧ Ordered {which} ∧ shoelace {which} < {goal} :=
  certify {which}_scan (by decide) (by decide +kernel)
theorem {which}_lt : shoelace {which} < {goal} :=
  {which}_certificate.2.2

#check {which}_certificate
#check {which}_lt
#print axioms {which}_certificate
#print axioms {which}_lt

"""

def prepare(source,dest,versions):
    tables=[(v,read_table(source,v)) for v in versions]
    setup(dest)
    modules=list(CORE)
    final=[]
    for name,rows in tables:
        groups,labels=emit_groups(dest,name,rows)
        modules.extend(groups)
        final.append(conclusion(name,rows,labels))
    closing=opening(modules)+''.join(final)+"""#print UpperArea.Line
#print meet
#print wedge
#print divisor
#print fanTerm
#print fanSum
#print start
#print shoelace
#print Ordered
#print edgeCheck
#check certify
#print axioms certify
end UpperArea
"""
    save(dest,'UpperArea',closing)
    modules.append('UpperArea')
    book={}
    for m in modules:
        src=(dest/(m+'.lean')).read_bytes()
        need(not re.search(rb'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b',src),
             ('unapproved declaration',m))
        book[m]=h(src)
    manifest=''.join(pin+'  '+m+'.lean\n' for m,pin in book.items())
    (dest/'sources.sha256').write_bytes(manifest.encode())
    print('SOURCES',len(book),h(manifest.encode()),flush=True)
    return book

def checks(output,versions):
    for target in ['certify']+[v+suffix for v in versions for suffix in ('_certificate','_lt')]:
        key="'UpperArea."+target+"'"
        rows=[s for s in output.splitlines() if s.startswith(key)]
        need(len(rows)==1,('expected one axiom statement',target,rows))
        line=rows[0]
        if 'does not depend on any axioms' in line:
            continue
        found=re.search(r'depends on axioms: \[([^\]]*)\]',line)
        need(found and {x.strip() for x in found[1].split(',')}<=POLICY,
             ('axiom policy',line))

def execute(dest,book,versions):
    env=env_for(dest)
    def run(cmd,log):
        stop()
        tick=time.monotonic()
        out=subprocess.run(cmd,cwd=dest,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        text=out.stdout.decode('utf8',errors='replace')
        (dest/log).write_bytes(out.stdout)
        print(text,end='',flush=True)
        print('END',log,'code',out.returncode,'seconds',round(time.monotonic()-tick,3),flush=True)
        need(out.returncode==0 and 'sorryAx' not in text and 'declaration uses' not in text,log)
        return text
    version=run(['lean','--version'],'version.log')
    need('version 4.33.1,' in version,version)
    for m,pin in book.items():
        need(h((dest/(m+'.lean')).read_bytes())==pin,'changed input')
        text=run(['lean','-j1','-s65536','-o',m+'.olean',m+'.lean'],m+'.log')
        need((dest/(m+'.olean')).stat().st_size>0,'missing object file')
        if m=='UpperArea':
            checks(text,versions)
    for m,pin in book.items():
        text=run(['leanchecker','-v',m],m+'.replay.log')
        need(('replaying '+m) in text.splitlines(),('replay missing',m))
        need(h((dest/(m+'.lean')).read_bytes())==pin,'source drift')
    print('KERNEL REPLAY PASS',len(book),'MODULES',flush=True)
    print('SHOELACE PASS',','.join(versions),'MEASURE AND PLACEMENT NOT PROVED HERE',flush=True)

def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('data',type=Path)
    p.add_argument('dest',type=Path)
    p.add_argument('--compact',action='store_true')
    p.add_argument('--emit-only',action='store_true')
    a=p.parse_args()
    scope=('compact',) if a.compact else ('compact','dense')
    dest=a.dest.resolve()
    if os.name=='nt' and not a.emit_only:
        need(os.environ.get('RESEARCH_GUARD_STOP_FILE'),'use the project research guard on Windows')
    book=prepare(a.data.resolve(),dest,scope)
    if not a.emit_only:
        execute(dest,book,scope)

if __name__=='__main__':
    main()
