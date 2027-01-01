"""Lean 4.33.1. Compile the generic modules and a two-block control polygon."""
from pathlib import Path
import os,sys,subprocess,shutil
HERE=Path(__file__).resolve().parent
CORE=('UpperAreaCore','UpperAreaProof','UpperAreaControl')

def setup(out):
    if os.name=='nt' and out.drive.upper()!='E:':
        raise ValueError('Windows build outputs belong on E:')
    out.mkdir(exist_ok=False,parents=True)
    for name in CORE:
        q=name+'.lean'
        shutil.copyfile(HERE/q,out/q)

def env_for(out):
    env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_PATH=str(out))
    for name in ('TMP','TEMP','TMPDIR'):
        env[name]=str(out)
    return env

def run(out,names,checker=True):
    env=env_for(out)
    version=subprocess.check_output(['lean','--version'],cwd=out,env=env,text=True).strip()
    if 'version 4.33.1,' not in version:
        raise ValueError(version)
    print(version,flush=True)
    for name in names:
        print('Checking',name,flush=True)
        subprocess.run(['lean','-j1','-s65536','-o',name+'.olean',name+'.lean'],cwd=out,env=env,check=True)
    if checker:
        for name in names:
            subprocess.run(['leanchecker','-v',name],cwd=out,env=env,check=True)

if __name__=='__main__':
    dest=Path(sys.argv[1]).resolve()
    setup(dest)
    run(dest,CORE)
    print('UPPER AREA SMOKE PASS')
