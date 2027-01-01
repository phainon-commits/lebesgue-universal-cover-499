"""Rebuild all four arithmetic libraries and verify the full lower certificate on Linux."""
from pathlib import Path
import os,sys,hashlib,json,subprocess,tempfile,uuid
BASE=Path(__file__).resolve().parent
EXPECTED=60445512758990871
COMMAND=[sys.executable,'-B','-I','-S','-W','error','-X','utf8','-u']
STAGES=('cutoff_exact.py cutoff29.py lower_all.py review_engine.py review_extra.py '
        'frontier_check_test.py frontier_twin_test.py audit.py audit.json review_multi.py '
        'direct_test.py twin.py edge.py edge_negative.py preflight27.py preflight27.py '
        'frontier_twin.py direct.py negative.py').split()

def require(value,what):
    if not value: raise ValueError(what)

def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()

def record(path):
    data=json.loads(path.read_bytes())
    require(data['manifest_sha256']==digest(BASE/'SHA256SUMS.txt'),'manifest')
    require(data['compiler']['checked_arithmetic'] is True and
            set(data['compiler']['binaries'])=={'engine.so','extra.so','multi.so','second.so'},'compiler')
    require(data['continuation']==dict(enabled=False,stages=[],raw_blocks=0),'expected a fresh run')
    require([s['name'] for s in data['steps']]==STAGES,'19 steps')
    require(data['denominator']==2**56 and data['strict_1e14']==83885000000381,'scale')
    for k in ('primary_numerator','direct_numerator','verified_numerator'):
        require(data[k]==EXPECTED,k)
    s={v['name']:v['result'] for v in data['steps']}
    require(s['direct.py']['counts']==s['audit.json']['counts']==[8488743,13906,365,8474527,32640918]
            and s['audit.json']['unresolved']==0,'raw counts')
    require(s['direct.py']['extra']==s['twin.py']['additional']==361026,'row count')
    require(s['preflight27.py']['patch_files']==55,'patch count')
    out=subprocess.check_output(COMMAND+['reviewer/check_accounting.py','.'],cwd=BASE)
    tests=json.loads(out)
    require(tests['positive']==2 and tests['negative']==28 and tests['sha']==digest(path),'controls')
    print('LOWER PASS',EXPECTED,'/',2**56,'19 steps, 0 unresolved, 55 patches, 361026 rows, 2+28 controls')
    print('RECEIPT',path.name,tests['sha'],data['seconds'],flush=True)

def main():
    require(sys.platform=='linux' and sys.version_info>=(3,11) and __debug__,
            'Linux and Python 3.11 or newer required, without -O')
    require(len(sys.argv)==1,'no options')
    import resource
    for which,n in [(resource.RLIMIT_AS,3*1024**3),(resource.RLIMIT_CPU,14400)]:
        old=resource.getrlimit(which)
        cap=min([n]+[v for v in old if v!=resource.RLIM_INFINITY])
        resource.setrlimit(which,(cap,cap))
    flag=BASE/('research_guard-stop-'+uuid.uuid4().hex+'.signal')
    print('To request a stop, create',flag,flush=True)
    before=set(BASE.glob('checked-*.json'))
    with tempfile.TemporaryDirectory(dir=BASE,prefix='temp-') as tmp:
        os.environ.update(TMP=tmp,TEMP=tmp,TMPDIR=tmp,RESEARCH_GUARD_STOP_FILE=str(flag))
        subprocess.run(COMMAND+['replay.py','--cc','clang','--checked-arithmetic'],cwd=BASE,check=True)
        fresh=set(BASE.glob('checked-*.json'))-before
        require(len(fresh)==1,'one new receipt expected')
        record(fresh.pop())

if __name__=='__main__':
    main()
