"""Local replay. The three production libraries and a separate arithmetic implementation are built locally.
Run with python -B -I -S -W error replay.py.
"""
import argparse, hashlib, json, os, shutil, subprocess, sys, tempfile
from pathlib import Path
from datetime import datetime,timezone
from time import perf_counter
ROOT=Path(__file__).resolve().parent
env=os.environ.copy()
def check(t,msg):
    if not t:raise ValueError(msg)
def stamp():return datetime.now(timezone.utc).isoformat(timespec='milliseconds')
def sha(p):
    with Path(p).open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def source_files():
    count=0
    for line in (ROOT/'SHA256SUMS.txt').read_text(encoding='utf-8').splitlines():
        key,name=line.split('  ',1)
        p=ROOT/name
        check(ROOT in p.resolve().parents,name)

        check(sha(p)==key,'file digest: '+name)
        count+=1
        yield p
    check(count>20,'short manifest')
def build(cwd,command,checked):
    compiler=shutil.which(command)
    check(compiler,'please point --cc to clang')
    print('compiler',compiler,flush=True)
    clang=Path(compiler)
    env['PATH']=str(clang.parent)+os.pathsep+env.get('PATH','')
    base=[str(clang),'-std=c11','-Wall','-Wextra','-Werror','-fno-math-errno','-O2']
    if checked:
        base += ['-fsanitize=signed-integer-overflow,shift,integer-divide-by-zero,array-bounds',
                 '-fsanitize-trap=all']
    version=subprocess.run([str(clang),'--version'],cwd=cwd,env=env,check=True,stdout=subprocess.PIPE)
    compiler_info=dict(clang=version.stdout.decode('utf8',errors='replace').splitlines()[0],
                       checked_arithmetic=checked,binaries={})
    if os.name=='nt':
        base+=['-ffreestanding','-fno-stack-protector','-fno-builtin','-shared','-nostdlib','-fuse-ld=lld','-Wl,--entry,entry','-Wl,--no-insert-timestamp']
        roots=sorted((clang.parent.parent/'lib'/'clang').glob('*/lib/windows/libclang_rt.builtins-x86_64.a'))
        check(roots,'Windows requires the MinGW clang builtins library')
        tail=[str(roots[-1])];ext='.dll'
    else:
        base+=['-fPIC','-shared']
        tail=[];ext='.so'
    compiler_info['flags']=base[1:]
    for src in ('engine','extra','multi','second'):
        subprocess.run(base+['-o',src+ext,src+'.c']+tail,check=True,cwd=cwd,env=env)
        compiler_info['binaries'][src+ext]=sha(cwd/(src+ext))
        print(src+ext,compiler_info['binaries'][src+ext],flush=True)
    return compiler_info
def verified_hist(root,audit,guard):
    cutoff=guard-838300
    total=below=0
    for i,expected in enumerate(audit['blocks']):
        src=root/f'block-{i:02}.json'
        payload=src.read_bytes()
        check(hashlib.sha256(payload).hexdigest()==expected,'audit block digest')
        b=json.loads(payload)
        check(b['block']==i and b['id']==audit['source'] and b['unresolved']==0,'audit block identity')
        rows=b['hist']
        check(len({k for k,n in rows})==len(rows) and
              all(type(n) is int and type(k) is int and 0<=k<=cutoff and n>0 for k,n in rows),
              'histogram entries')
        screened=sum(n for k,n in rows if k<cutoff)
        check(sum(n for k,n in rows)==b['counts'][3] and screened==b['weak'],'audit histogram')
        total+=b['counts'][3]
        below+=screened
    check(total==audit['counts'][3],'total area leaves')
    return below

def balance(conf,audit,bound,confirm,second):
    """Audit the claimed conclusion and reconcile both traversals without rounding."""
    d=1<<56
    level=conf['lower']
    target=conf['numerator']
    check(conf['denominator']==d==second['denominator']==bound['twice_den'],'dyadic scale')
    check(d*level<target*10**6<=d*conf['guard']+10**6,'strict requested target')
    check(target*10**7<d*8390831,'independent offset margin')
    check(target==second['numerator']<=bound['verified_numerator'],'both arithmetic paths')
    check(bound['verified_numerator']==min(bound['min_patch'],bound['raw_min']),'minimum case')
    check(bound['strict_1e14']==(bound['verified_numerator']*10**14-1)//d,'decimal truncation')
    check(audit['cert']==conf['certificate_sha256']==bound['domain'],'same domain')
    m=confirm['counts']
    a=second['proof']
    check(confirm['blocks']==list(range(55)) and len(audit['blocks'])==55,'55 blocks')
    splits,links,caps,area,fans=audit['counts']
    check(55+splits==links+caps+area and fans>=area>0,'main binary trees')
    check(m['additional']==bound['additional']==second['extra']==conf['rows'],'complete patch rows')
    check(m['automatic']+m['additional']==m['original_subthreshold']==bound['original_subthreshold'],'initial split')
    retained=m.get('retained',0)
    check(retained==bound['retained']==confirm['retained'] and retained+m['original_subthreshold']<=area,'screened leaves')
    check(type(retained)is int and retained>=0 and
          type(audit['screened'])is int and 0 < audit['screened']==retained+m['original_subthreshold'] <= area,
          'screened histogram sum')
    check(level==bound['target']==confirm['target'] and conf['guard']==confirm['guard'],'identity of cutoff')
    check(bound['minimum_uniform']==d*level//10**6+1,'strict dyadic target')
    if not retained:
        check(bound['raw_arg']==['screened_by_guard'] and bound['raw_min']==d*conf['guard']//10**6+1,'guard sentinel')
    if level==conf['guard']:
        check(retained==0 and target==bound['minimum_uniform'],'guard endpoint')
    check(bound['raw_min']==confirm['raw_min'] and bound['min_patch']==confirm['min_patch'],'two minima')
    check(confirm['verified_numerator']==bound['verified_numerator'],'replay agrees')
    check(m.get('A',0)==0,'unsupported single insertions')
    for key in ('link','D','B','W','split'):
        check(a.get(key,0)==m.get(key,0),'independent count '+key)
    check(m['additional']+m['split']==sum(m.get(key,0) for key in ('link','D','B','W')),'supplemental binary trees')
    check(a['extended']==sum(bound['case_counts'].values()) and
          a.get('reused',0)==sum(bound['twin_counts'].values()),'unary nodes')
    check(0<=a.get('reused',0)<=a['extended'],'reuse is a subset')

class LocalHistory:
    """Reuse only checkpoints produced by this local run. The default replay never reads a cache."""
    def __init__(self,tag,meta):
        self.folder=None
        self.restored=[]
        self.key=meta
        self.blocks=0
        if not tag:return
        import re
        check(re.fullmatch(r'[a-z][a-z0-9]{1,35}',tag),'invalid local checkpoint id')
        path=ROOT/('replay-cache-'+tag)
        check(path.resolve()==path and path.parent==ROOT,'local state directory')
        path.mkdir(exist_ok=True)
        self.folder=path
        self.dump('identity.json',meta)
    def file(self,k):
        p=self.folder/k
        check(p.parent==self.folder and p.resolve()==p,'state path')
        return p
    def dump(self,k,value):
        f=self.file(k)
        if f.exists():
            check(json.loads(f.read_bytes())==value,'conflicting receipt: '+k)
            return
        with tempfile.NamedTemporaryFile('wb',dir=self.folder,delete=False)as out:
            out.write(json.dumps(value,sort_keys=True).encode())
        Path(out.name).replace(f)
    def load_raw(self,work):
        folder=work/'lower'/'traces'
        folder.mkdir(exist_ok=True)
        for i in range(55):
            name='block-%02d'%i
            f=self.file(name+'.json')
            if not f.is_file():break
            d=json.loads(f.read_bytes())
            b=self.file(name+'.bin')
            check(d['block']==i and d['trace']==sha(b),'local block payload')
            shutil.copyfile(b,folder/b.name)
            shutil.copyfile(f,folder/f.name)
            self.blocks+=1
        print(stamp(),'local input blocks',self.blocks,flush=True)
    def save_raw(self,work):
        for i in range(self.blocks,55):
            name='block-%02d'%i
            f=work/'lower'/'traces'/(name+'.json')
            if not f.is_file():break
            d=json.loads(f.read_bytes())
            b=f.with_suffix('.bin')
            check(d['block']==i and d['trace']==sha(b),'block payload at checkpoint')
            with tempfile.NamedTemporaryFile('wb',dir=self.folder,delete=False)as out:
                with b.open('rb')as inp:shutil.copyfileobj(inp,out)
            dest=self.file(b.name)
            check(sha(out.name)==d['trace'],'local copy')
            Path(out.name).replace(dest)
            self.dump(name+'.json',d)
            print(stamp(),name,'saved',flush=True)
    def heavy(self,source):
        return self.folder and source in ('twin.py','frontier_twin.py','direct.py')
    def metadata(self,source,args,work):
        index=sha(work/'lower'/'traces'/'audit.json')
        return dict(source=source,args=list(args),header=self.key,raw=index)
    def reuse(self,source,args,work):
        if not self.heavy(source):return None
        f=self.file(source+'.json')
        if not f.is_file():return None
        d=json.loads(f.read_bytes())
        check(d['id']==self.metadata(source,args,work),'local stage key')
        item=d['item']
        check(d['digest']==self.digest(item) and item['name']==source and item['args']==list(args),
              'local stage body')
        self.restored.append(source)
        print(stamp(),'reused local stage',source,item['start'],item['end'],flush=True)
        return item
    def digest(self,item):
        return hashlib.sha256(json.dumps(item,sort_keys=True).encode()).hexdigest()
    def record(self,source,args,work,item):
        if not self.heavy(source):return
        item=json.loads(json.dumps(item))
        self.dump(source+'.json',dict(id=self.metadata(source,args,work),digest=self.digest(item),item=item))
def stop63():
    flag=env.get('RESEARCH_GUARD_STOP_FILE')
    if flag and Path(flag).exists():raise SystemExit(75)

def main():
    from pathlib import Path as _GuardPath66
    import sys as _guard_sys66
    _guard_sys66.path.insert(0, str(_GuardPath66(__file__).resolve().parent))
    from guard66 import require_guard as _require_guard66
    _require_guard66()
    parser=argparse.ArgumentParser()

    parser.add_argument('--cc',default='clang')
    parser.add_argument('--checked-arithmetic',action='store_true',
                        help='Clang traps on signed overflow, invalid shifts, integer division by zero and statically bounded array violations')
    parser.add_argument('--local-checkpoint',help='private continuation id for this host only. Omit for fresh replay')
    options=parser.parse_args()
    stop63()
    check(sys.version_info>=(3,11),'Python >=3.11')
    s0=perf_counter()
    print(stamp(),'start',sys.version.split()[0],flush=True)
    data=list(source_files())
    print(len(data),'checksums OK',flush=True)
    ledger=[]
    with tempfile.TemporaryDirectory(dir=ROOT,prefix='replay-') as folder:
        work=Path(folder).resolve()
        check(work.parent==ROOT,'isolated working directory')
        env.update(TMP=folder,TEMP=folder,TMPDIR=folder,PYTHONDONTWRITEBYTECODE='1')
        for src in data:
            if src.suffix not in ('.c','.h','.py','.json','.jsonl','.h8c'):continue
            dest=work/src.relative_to(ROOT)
            dest.parent.mkdir(exist_ok=True,parents=True)
            shutil.copyfile(src,dest)
        def run(folder,source,*args,as_json=True):
            stop63()
            saved=history.reuse(source,args,work)
            if saved:
                ledger.append(saved)
                return saved['result']
            cwd=work/folder
            start=stamp()
            print(start,source,*args,flush=True)
            p=subprocess.run([sys.executable,'-B','-E','-s','-S','-X','utf8','-W','error',source,*map(str,args)],cwd=cwd,env=env,stdout=subprocess.PIPE)
            if p.returncode==75:raise SystemExit(75)
            p.check_returncode()
            text=p.stdout.decode('utf-8')
            obj=json.loads(text) if as_json else {'last_line':text.splitlines()[-1]}
            ledger.append(dict(name=source,args=args,start=start,end=stamp(),result=obj))
            history.record(source,args,work,ledger[-1])
            print(stamp(),source,'PASS',flush=True)
            return obj
        conf=json.loads((work/'release.json').read_bytes())
        trial=conf['lower']
        guard=conf['guard']
        check((trial,guard)==(838850,839083),'invalid high release level')
        stop63()
        compiler_info=build(work/'lower',options.cc,options.checked_arithmetic)
        history=LocalHistory(options.local_checkpoint,dict(manifest=sha(ROOT/'SHA256SUMS.txt'),
                     executable=sha(Path(sys.executable)),python=sys.version,compiler=compiler_info))
        cutoff=run('frame','cutoff_exact.py')
        check(cutoff['area_lower_bound_dec_floor_1e15']>=839020000000000,'large offsets')
        from contract66 import cutoff as cutoff66
        cutoff66(run('frame','cutoff29.py'))
        sanity=run('cap','lower_all.py')
        check(sanity['roots']==55 and sanity['root_cover_count']==12 and sanity['independent_cutoff_floor_1e12']>=838762097450,'independent geometry')
        check(len(sanity['trial_samples'])==24 and sum(c['points']for c in sanity['trial_samples'])==11200,'trial data')
        run('area','review_engine.py')
        run('area','review_extra.py')
        tests=run('reviewer','frontier_check_test.py')
        check(tests['passed']>=42,'synthetic frontier tests')
        more=run('reviewer','frontier_twin_test.py')
        check(more['passed']>=28,'synthetic repeated body tests')
        if history.folder:
            history.load_raw(work)
            try:run('lower','audit.py','traces',as_json=False)
            finally:history.save_raw(work)
        else:run('lower','audit.py','traces','--fresh',as_json=False)
        audit=json.loads((work/'lower'/'traces'/'audit.json').read_bytes())
        check(audit['cert']==conf['certificate_sha256'] and audit['unresolved']==0,'raw H8C proof')
        audit['screened']=verified_hist(work/'lower'/'traces',audit,guard)
        ledger.append(dict(name='audit.json',result=audit))
        test=run('area','review_multi.py')
        check(len(test['malformed'])==11,'malformed B')
        real=run('reviewer','direct_test.py')
        check(real['negative']>=21,'independent arithmetic controls')
        bound=run('lower','twin.py','traces','patch',trial)
        check(bound['verified_numerator']>=conf['numerator'],'sharp minimum')
        check(bound['minimum_uniform']*10**6>trial*bound['twice_den'] and bound['twice_den']==2**56,'lower claim')
        check(bound['additional']==conf['rows'],'patch row count')
        (work/'lower'/'result.json').write_text(json.dumps(bound),encoding='utf8')
        edge=run('reviewer','edge.py')
        check(edge['sign_tests']==112 and len(edge['checked'])>=2 and edge['denominator']==1<<56,'narrow margin samples')
        check(all(t['python_numerator']>=t['requested_numerator'] for t in edge['checked']),'spot-check target')
        samples=run('reviewer','edge_negative.py')
        check(samples['rejected']==12 and samples['positive']==len(edge['checked']),'sample regression')
        ms=run('reviewer','preflight27.py','--self-test')
        check(ms['positive']>=3 and ms['negative']>=15,'release binding tests')
        linked=run('reviewer','preflight27.py','--fresh','../lower/result.json')
        check(linked['published_numerator']==conf['numerator'] and linked['replay_numerator']==bound['verified_numerator']
              and linked['rows']==conf['rows'] and linked['patch_files']==55,'release binding')
        confirm=run('reviewer','frontier_twin.py','--source','../lower','--audit','../lower/traces',
                    '--patch','../lower/patch','--guard',guard,'--level',trial,'--replay','--report','../lower/result.json')
        check(confirm['production_report_matches'] and confirm['verified_numerator']==bound['verified_numerator'],'cross-check')
        second=run('reviewer','direct.py','--numerator',conf['numerator'])
        check(second['full'] and second['counts']==audit['counts'] and second['numerator']==conf['numerator'],'direct proof from raw H8C')
        check(second['extra']==bound['additional'] and second['proof']['B']==bound['counts']['simultaneous'],'direct proof counts')
        check(second['proof'].get('reused',0)==sum(bound['twin_counts'].values()),'direct repetition counts')
        balance(conf,audit,bound,confirm,second)
        reject=run('.','negative.py','traces','patch',trial)
        check(reject['rejected']==26 and len(reject['details'])==26 and
              reject['details'][-1][0]=='full replay float alias','negative cases')
        list(source_files())
    record={'completed_utc':stamp(),'compiler':compiler_info,'python':sys.version.split()[0],'seconds':round(perf_counter()-s0,3),'steps':ledger,
            'manifest_sha256':sha(ROOT/'SHA256SUMS.txt'),'verified_numerator':conf['numerator'],'primary_numerator':bound['verified_numerator'],'direct_numerator':second['numerator'],
            'denominator':bound['twice_den'],'strict_1e14':(10**14*conf['numerator']-1)//bound['twice_den']}
    record['continuation']=dict(raw_blocks=history.blocks,stages=history.restored,
                                enabled=bool(options.local_checkpoint))
    path=ROOT/('checked-'+datetime.now(timezone.utc).strftime('%Y%m%dT%H%M%S%fZ')+'.json')
    with path.open('x',encoding='utf-8') as f:json.dump(record,f,sort_keys=True,indent=2)
    print(stamp(),'PASS',len(ledger),'steps',record['seconds'],'s',path,flush=True)
if __name__=='__main__':main()
