"""Generate, kernel-check and replay two exact signed polynomial minima.

python -B -I -S -W error -X utf8 -u emit_sign.py NEW_DIRECTORY [--emit-only]
The arithmetic in this file only proposes prices, pivots and the target.
"""
from pathlib import Path
from hashlib import sha256
from argparse import ArgumentParser
import json, os, re, shutil, subprocess, time

ROOT=Path(__file__).resolve().parent
INPUT='d7d570d07d2e6f553a8029466702cd9a2d043d2b19c9dd25ce8dd3e7a272b9f7'
SOURCE='dee378cb7a9d2297666219257c9c29e420ab215560c868ba754dc9e96969de88'
Q=1<<55
F2=(200*Q*(1<<256))**2
PER_PAGE=4
CASES={'patch':(209,22,26,9),'retained':(87,14,1,0)}
ALLOWED={'propext','Classical.choice','Quot.sound'}

def need(cond,msg):
    if not cond:
        raise ValueError(msg)

def stop():
    f=os.environ.get('RESEARCH_GUARD_STOP_FILE')
    if f and Path(f).is_file():
        raise SystemExit(75)

def digest(b):
    return sha256(b).hexdigest()

def bits(mask):
    while mask:
        i=mask&-mask
        yield i
        mask^=i

def parity(x):
    return -1 if x.bit_count()%2 else 1

def validate(name,case):
    count,d,_,_=CASES[name]
    need(len(case['coefficients'])==count,'coefficient count')
    live=0
    previous=-1
    for mask,c in case['coefficients']:
        need(type(mask) is int and previous<mask<1<<28 and mask.bit_count()<=2,'mask')
        need(type(c) is int and c and c.bit_length()<=4096,'coefficient')
        live|=mask
        previous=mask
    arg=case['argmin_negative_mask']
    need(live.bit_count()==d==case['dimension'] and 0<=arg and arg&~live==0,'assignment')
    best=sum(v*parity(mask&arg) for mask,v in case['coefficients'])
    need(best==case['minimum'],'attainment')
    den=case['total_weight']*F2
    need(den==case['divisor'] and den>0,'divisor')
    n,r=divmod(best*Q,den)
    need(n==case['python_numerator'] and r==case['remainder'],'quotient or remainder')
    need(n-case['requested_numerator']==case['surplus']>=0,'threshold')
    return live

def allocate(q,free):
    """Greedy routing for a proposed affine bound after reorienting free signs."""
    loads={i:q.get(i,0) for i in bits(free)}
    budget={}
    for m,v in q.items():
        if m.bit_count()!=2:
            continue
        i,j=bits(m)
        if v>0:
            loads[i]+=v
            loads[j]+=v
        elif v<0:
            budget[i,j]=budget[j,i]=-v
    while True:
        pred={i:0 for i in loads if loads[i]>0}
        queue=list(pred)
        sink=0
        for i in queue:
            if loads[i]<0:
                sink=i
                break
            for j in loads:
                if j not in pred and budget.get((i,j),0)>0:
                    pred[j]=i
                    queue.append(j)
        if not sink:
            break
        j=sink
        path=[]
        amount=-loads[sink]
        while pred[j]:
            i=pred[j]
            amount=min(amount,budget[i,j])
            path.append((i,j))
            j=i
        amount=min(amount,loads[j])
        need(amount>0,'flow')
        loads[j]-=amount
        loads[sink]+=amount
        for u,v in path:
            budget[u,v]-=amount
            budget[v,u]+=amount
    route={i|j:w+q[i|j] for (i,j),w in budget.items() if i<j}
    low=sum(q.values())-2*sum(max(v,0) for v in loads.values())
    pivot=max(loads,key=lambda i:(loads[i],-i)) if loads else 0
    return low,pivot,route

def offer(terms,free,neg,arg):
    # Reorienting variables is only a generation convenience. Prices for the
    # original input order and signs are the sole input to the Lean leaf proof.
    q={}
    for mask,v in terms:
        k=mask&free
        q[k]=q.get(k,0)+v*parity(mask&neg)*parity(k&arg)
    low,pivot,route=allocate(q,free)
    result=[]
    for mask,v in terms:
        i=(mask&-mask)&free
        j=(mask^(mask&-mask))&free
        w=v*parity(mask&neg)
        if i and j:
            s,t=parity(i&arg),parity(j&arg)
            a=w*s*t
            if a>0:
                result.append((a*s,a*t))
            else:
                r=route[i|j]
                result.append((r*s,-r*t))
        else:
            result.append((w if i else 0,w if j else 0))
    return low,pivot,result

def audit_leaf(terms,free,neg,prices):
    need(len(terms)==len(prices),'length')
    linear={i:0 for i in bits(free)}
    constant=0
    for (m,c),(u,v) in zip(terms,prices):
        i=m-(m&(m-1))
        j=m-i
        i&=free
        j&=free
        xs=[1,-1] if i else [1]
        ys=[1,-1] if j else [1]
        constant+=min(x*y*c*parity(m&neg)-u*x-v*y for x in xs for y in ys)
        linear[i]=linear.get(i,0)+u
        linear[j]=linear.get(j,0)+v
    return constant-sum(abs(v) for v in linear.values())

def literal(xs):
    return '[\n  '+',\n  '.join('('+str(a)+','+str(b)+')' for a,b in xs)+'\n]'

def header(modules):
    return '\n'.join('import '+m for m in modules)+'''

namespace SignCube
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

'''

def emit_case(name,case):
    live=validate(name,case)
    terms=case['coefficients']
    m=case['minimum']
    arg=case['argmin_negative_mask']
    w=case['total_weight']
    n=case['python_numerator']
    target=case['requested_numerator']
    surplus=case['surplus']
    rem=case['remainder']
    lines=[f'def {name}Rows : Terms := '+literal(terms),
           f'def {name}Min : Int := {m}',f'def {name}Node : Poly := {name}Rows.map decode']
    leaves=[]
    forks=[]
    def visit(label,free,neg,depth):
        stop()
        low,pivot,prices=offer(terms,free,neg,arg)
        if low>=m:
            need(audit_leaf(terms,free,neg,prices)==low,'local minorant')
            leaves.append((label,depth,prices))
            return
        need(depth<10 and pivot and pivot&free,'subdivision limit')
        for tag,b in [('L',False),('R',True)]:
            lines.append(f'def {label+tag} : Poly := {label}.map (freeze {pivot} {str(b).lower()})')
            visit(label+tag,free^pivot,neg|(pivot if b else 0),depth+1)
        forks.append(f'''theorem {label}_ok : Lower {label} {name}Min :=
  fork (p := {label}) {pivot} {label}L_ok {label}R_ok''')
    visit(name+'Node',live,0,0)
    expected=CASES[name]
    sizes=[d for _,d,_ in leaves]
    need((len(leaves),max(sizes))==expected[2:],'unexpected tree')
    need(sum(1<<(expected[1]-d) for d in sizes)==1<<expected[1],'coverage')
    print('CASE',name,'terms',len(terms),'dimension',live.bit_count(),
          'leaves',len(leaves),'max depth',max(sizes),'arg',arg,
          'numerator',n,'requested',target,'surplus',surplus,flush=True)
    final='\n'.join(forks)+f'''

theorem {name}_exact : Minimum {name}Rows {arg} {name}Min :=
  attained {name}Node_ok (by decide +kernel)

theorem {name}_quotient :
    numerator {name}Rows {w} (flags {arg}) = {n} ∧
      ∀ x, {n} ≤ numerator {name}Rows {w} x :=
  numerator_min (w := {w}) (n := {n}) {name}_exact (by decide +kernel) (by decide +kernel)

theorem {name}_required (x : Assignment) :
    {target} + {surplus} ≤ numerator {name}Rows {w} x :=
  Int.le_trans (by decide : ({target} : Int) + {surplus} ≤ {n}) ({name}_quotient.2 x)

theorem {name}_remainder :
    0 < divisor {w} ∧ {name}Min * Q = {n} * divisor {w} + {rem} ∧
    0 ≤ ({rem} : Int) ∧ ({rem} : Int) < divisor {w} := by decide +kernel

#print {name}Min
#check {name}_exact
#check {name}_quotient
#check {name}_required
#print axioms {name}_exact
#print axioms {name}_quotient
#print axioms {name}_required
#print axioms {name}_remainder
'''
    return '\n\n'.join(lines),leaves,final

def generate(dest):
    raw=(ROOT/'two_cases.json').read_bytes()
    need(digest(raw)==INPUT,'input digest')
    data=json.loads(raw)
    need(data['source_sha256']==SOURCE and set(data['cases'])==set(CASES),'case provenance')
    if os.name=='nt':
        need(dest.drive.upper()=='E:','Windows output belongs on E:')
    dest.mkdir(parents=True,exist_ok=False)
    book={}
    def write(name,src):
        need(not re.search(r'\b(sorry|admit|sorryAx|native_decide|unsafe|extern|axiom|implemented_by|run_tac|elab|macro|initialize)\b',src),
             ('declaration policy',name))
        b=src.encode('utf8')
        with (dest/(name+'.lean')).open('xb') as f:
            f.write(b)
        book[name]=digest(b)
    for name in ['SignCore','SignControls']:
        write(name,(ROOT/(name+'.lean')).read_text('utf8'))
    meta=[]
    blocks=[]
    finals=[]
    for name in CASES:
        summary,leaves,final=emit_case(name,data['cases'][name])
        meta.append(summary)
        blocks.extend((name,j,p) for j,_,p in leaves)
        finals.append(final)
    write('SignData',header(['SignCore'])+'\n\n'.join(meta)+'\n\nend SignCube\n')
    src=(dest/'SignData.lean').read_text('utf8')
    for name in CASES:
        body=src.split('def '+name+'Rows : Terms := [',1)[1].split(']',1)[0]
        pairs=[[int(i),int(j)] for i,j in re.findall(r'\(([0-9]+),(-?[0-9]+)\)',body)]
        need(pairs==data['cases'][name]['coefficients'],'literal readback')
    pages=[]
    for i,start in enumerate(range(0,len(blocks),PER_PAGE)):
        label='SignPage'+str(i).zfill(2)
        page=header(['SignData'])
        for name,j,prices in blocks[start:start+PER_PAGE]:
            page+=f'''def {j}Fees : Prices := {literal(prices)}

theorem {j}_ok : Lower {j} {name}Min :=
  leaf {j} {j}Fees {name}Min (by decide +kernel)

'''
        write(label,page+'end SignCube\n')
        pages.append(label)
    write('SignMinima',header(pages)+'\n'.join(finals)+"""
#print polynomial
#print decode
#print flags
#print Minimum
#print numerator
#print divisor
#print F2
#print Q
end SignCube
""")
    manifest=''.join(sha+'  '+m+'.lean\n' for m,sha in book.items()).encode()
    (dest/'sources.sha256').write_bytes(manifest)
    print('SIGN SOURCES',len(book),'manifest',digest(manifest),flush=True)
    return book

def audit(m,src,text):
    expected=re.findall(r'(?m)^#print axioms ([\w.]+)',src)
    for name in expected:
        pat="'(?:\\w+\\.)*"+re.escape(name)+r"'\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
        found=re.findall(pat,text)
        need(len(found)==1,('missing or repeated audit',m,name))
        deps={item.strip() for item in found[0].split(',') if item.strip()}
        need(deps<=ALLOWED,('unexpected dependency',m,name,deps))
    return len(expected)

def execute(dest,book):
    env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_PATH=str(dest))
    for var in ('TMP','TEMP','TMPDIR'):
        env[var]=str(dest)
    def run(args,log):
        stop()
        t=time.monotonic()
        r=subprocess.run(args,cwd=dest,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,env=env)
        (dest/log).write_bytes(r.stdout)
        text=r.stdout.decode('utf8',errors='replace')
        print(text,end='',flush=True)
        print('END',log,r.returncode,'seconds',round(time.monotonic()-t,3),flush=True)
        need(r.returncode==0 and 'declaration uses' not in text and 'sorryAx' not in text,log)
        return text
    need('version 4.33.1,' in run(['lean','--version'],'version.log'),'toolchain')
    count=0
    for m,pin in book.items():
        raw=(dest/(m+'.lean')).read_bytes()
        need(digest(raw)==pin,'source drift')
        text=run(['lean','-j1','-s65536','-o',m+'.olean',m+'.lean'],m+'.log')
        count+=audit(m,raw.decode('utf8'),text)
    need(count==13,'audit count')
    for m,pin in book.items():
        text=run(['leanchecker','-v',m],m+'.replay.log')
        need('replaying '+m in text.splitlines(),('replay missing',m))
        need(digest((dest/(m+'.lean')).read_bytes())==pin,'changed source')
    print('SIGN KERNEL PASS',len(book),'modules',count,'axiom reports',flush=True)
    print('Two polynomial minima only. Geometric inputs and other leaves are outside this check.')

def main():
    p=ArgumentParser(description=__doc__,allow_abbrev=False)
    p.add_argument('dest',type=Path)
    p.add_argument('--emit-only',action='store_true')
    a=p.parse_args()
    if os.name=='nt' and not a.emit_only:
        need(os.environ.get('RESEARCH_GUARD_STOP_FILE'),'use the project research guard on Windows')
    dest=a.dest.resolve()
    book=generate(dest)
    if not a.emit_only:
        execute(dest,book)

if __name__=='__main__':
    main()
