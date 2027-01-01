"""Audit and independently replay the new proof roots using the pinned toolchain."""
from pathlib import Path
import sys, os, subprocess, re, hashlib
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import verify
MODULES = ['LowerRoots', 'Lower838850', 'UpperPlacement', 'LowerTrials', 'UpperAreaCore', 'UpperAreaBridge']

def check(v, msg):
    if not v: raise ValueError(msg)

def main():
    todo = verify.sources()
    names = {m for m,p,d in todo}
    for name in MODULES:
        p = (ROOT/'upper-area' if name in ('UpperAreaCore','UpperAreaProof') else ROOT)/(name+'.lean')
        src = p.read_text('utf8')
        check(not re.search(r'\b(sorry|sorryAx|admit|axiom|native_decide|ofReduceBool|ofReduceNat|unsafe|extern|implemented_by|run_tac|elab|macro|initialize)\b', src), name)
        check(all(i in names or i.startswith(('Mathlib.','Init.')) for i in re.findall(r'(?m)^(?:public )?import ([\w.]+)',src)), name)
        names.add(name)
        todo.append((name,p,[]))
    if sys.argv[1:]==['cache']:
        verify.download(todo)
        return
    check(sys.argv[1:]==['check'], 'check or cache')
    out = ROOT/'.lake/build/lib/lean'
    out.mkdir(exist_ok=True, parents=True)
    total=0
    for name,p,_ in todo[-len(MODULES):]:
        src = p.read_text('utf8')
        print('CHECK',name,hashlib.sha256(p.read_bytes()).hexdigest(),flush=True)
        cmd=['lean','-j1','-s65536','-R',str(p.parent),'-o',str(out/(name+'.olean')),str(p)]
        result=subprocess.run(cmd,cwd=ROOT,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        print(result.stdout,flush=True)
        result.check_returncode()
        audits = verify.parse_axioms(src,result.stdout)
        check((audits or name in ('UpperAreaCore','UpperAreaProof')) and len(audits)==src.count('#print axioms '), 'incomplete axiom audit for '+name)
        print('AXIOMS PASS',name,len(audits),flush=True)
        total+=len(audits)
    verify.replay(todo[-len(MODULES):])
    print('ARCHIVE LEAN PASS',len(MODULES),'modules',total,'axiom checks')

if __name__=='__main__': main()
