import json,sys,copy,hashlib
from pathlib import Path
from datetime import datetime,timezone
def now():return datetime.now(timezone.utc).isoformat(timespec='milliseconds')
def binding(d):
    from importlib.util import spec_from_file_location,module_from_spec
    spec=spec_from_file_location('release_runner',d/'replay.py')
    runner=module_from_spec(spec)
    spec.loader.exec_module(runner)
    return runner.balance
def test(d):
    started=now()
    balance=binding(d)
    a=sorted(d.glob('checked*.json'))[-1]
    keys={e['name']:e["result"] for e in json.loads(a.read_bytes())['steps']}
    good=[json.loads((d/'release.json').read_bytes())]+[keys[k] for k in ['audit.json','twin.py','frontier_twin.py','direct.py']]
    balance(*good)
    bad=[
     (0,'lower',good[0]['lower']+1),(0,'numerator',2**56),(0,'denominator',2**55),
     (1,'cert','X'),(1,'blocks',[]),(1,'counts',[8488744,13906,365,8474527,32640918]),
     (2,'verified_numerator',1),(2,'strict_1e14',83840000001000),(2,'additional',0),
     (3,'blocks',list(range(54))),(3,'counts.automatic',0),(3,'counts.retained',-1),
     (3,'counts.A',1),(4,'numerator',2**56),(4,'proof.split',0),(4,'proof.link',0),
     (4,'proof.B',0),(4,'proof.W',0),(4,'proof.D',0),(4,'proof.reused',-1),(4,'proof.extended',0),
     (2,'minimum_uniform',0),(2,'target',0),(3,'retained',-1),(3,'raw_min',-1),(3,'min_patch',-1),(3,'guard',0),(3,'verified_numerator',0)]
    rejected=[]
    for n,field,value in bad:
        mutated=copy.deepcopy(good)
        h=mutated[n];s=field.split('.')
        for k in s[:-1]:h=h[k]
        if h.get(s[-1])==value:raise ValueError('mutation has no effect')
        h[s[-1]]=value
        try:balance(*mutated)
        except ValueError as exc:rejected.append([n,field,str(exc)])
        else:raise AssertionError(('accepted',n,field))
    balance(*good)
    print(json.dumps(dict(input=str(a),start=started,finish=now(),positive=2,negative=len(rejected),causes=rejected,sha=hashlib.sha256(a.read_bytes()).hexdigest()),indent=2))
if __name__=='__main__':
    if not __debug__:raise ValueError("requires Python assertions")
    test(Path(sys.argv[1]) if len(sys.argv)==2 else Path(__file__).resolve().parents[1])
