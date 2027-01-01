"""Replay the frontier after audit.py, including the optional added trial.
Give a fresh, matching audit directory to obtain a full certificate.
"""
from augment import *
import contextlib,io

def hashset(folder):
    ext='extra.'+('dll' if os.name=='nt' else 'so')
    sources=SRC+('addcore.py','core7.h','extra.c',ext,'seal.py','trace.py','project.py','patch.py','augment.py')
    hashes={p:sha(p) for p in sources}
    files={p.name:sha(p) for p in [folder/f'f{i:02}.jsonl' for i in range(55)]}
    return dict(implementation=hashes,patches=files)
def seal(bd,folder,level):
    stamp=now()
    before=hashset(folder)
    r=StrongReplay(level)
    f=io.StringIO()
    with contextlib.redirect_stdout(f):r.run(bd,folder)
    main=audited(bd)
    check(before==hashset(folder),'changed files')
    result=json.loads(f.getvalue())
    check(r.least>r.goal)
    result.update(case_counts=dict(r.seen),minimum_uniform=r.goal+1,
        base=main['source'],inputs=before,domain=main['cert'],audit_digest=sha(bd/'audit.json'),
        start_utc=stamp,finish_utc=now())
    return result
if __name__=='__main__':
    r=seal(Path(sys.argv[1]),Path(sys.argv[2]),int(sys.argv[3]))
    print(json.dumps(r,sort_keys=True,indent=2))
