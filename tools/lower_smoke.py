"""Check the Linux port and historical receipt without reading the large data files."""
from pathlib import Path
import hashlib, json, os, resource, shutil, subprocess, sys, tempfile, uuid
ROOT=Path(__file__).resolve().parents[1]
SRC=ROOT/'Lower850'
def need(v,msg):
    if not v: raise ValueError(msg)
def main():
    need(sys.platform=='linux' and __debug__,'run on Linux')
    for file in ['SHA256SUMS.txt','RECEIPTS.sha256']:
        for row in (SRC/file).read_text('utf8').splitlines():
            sig,k=row.split('  ',1)
            if k=='lower/dominio_838300.h8c' or k.startswith('lower/patch/'):continue
            need(hashlib.sha256((SRC/k).read_bytes()).hexdigest()==sig,k)
    for item,cap in [(resource.RLIMIT_CPU,900),(resource.RLIMIT_AS,3*1024**3)]:
        resource.setrlimit(item,(cap,cap))
    with tempfile.TemporaryDirectory() as temp:
        dest=Path(temp).resolve()/'smoke'
        shutil.copytree(SRC,dest)
        sys.path.insert(0,str(dest))
        import guard66
        def reject():
            try: guard66.require_guard()
            except (ValueError,SystemExit):return
            raise ValueError('failed Linux guard control')
        reject()
        flag=dest/('research_guard-stop-'+uuid.uuid4().hex+'.signal')
        os.environ.update(TMP=str(dest),TEMP=str(dest),TMPDIR=str(dest),RESEARCH_GUARD_STOP_FILE=str(flag))
        need(guard66.require_guard()==flag,'valid guard')
        flag.touch()
        reject()
        flag.unlink()
        import replay
        cc=replay.build(dest/'lower','clang',True)
        need(cc['checked_arithmetic'] and len(cc['binaries'])==4,'checked C arithmetic')
        def run(folder,source,*args):
            p=subprocess.run([sys.executable,'-B','-E','-s','-S','-X','utf8','-W','error',source,*args],
                 cwd=dest/folder,stdout=subprocess.PIPE,check=True)
            print('PASS',source,flush=True)
            return json.loads(p.stdout)
        from contract66 import cutoff
        cutoff(run('frame','cutoff29.py'))
        need(run('frame','cutoff_exact.py')['area_lower_bound_dec_floor_1e15']>=839020000000000,'cutoff')
        need(run('reviewer','preflight27.py','--self-test')['negative']>=15,'binding tests')
        print('LOWER SMOKE PASS, large data excluded')
if __name__=='__main__':main()
