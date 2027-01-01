"""Synthesize the e=.000270 polygon, then independently check the frozen output."""
from pathlib import Path
from hashlib import sha256
import argparse,json,sys
H=Path(__file__).resolve().parent
sys.path.insert(0,str(H))
import joint188 as gen
import audit188 as audit
from chord152 import check
CHECKPOINTS={'compact':(1,499),'dense':(96,None)}

def run(kind,emit=False,restore=False):
    factor,want=CHECKPOINTS[kind]
    path=H/(kind+'188.json')
    if not restore:
        M=gen.agenda()
        rows=gen.construct(M,kind,factor,want is not None)
        info=gen.exact(rows)
        if want is not None:
            check(info['count']==want,'size')
        check(audit.Q(info['integral'][1])<audit.Q(audit.GOALS[kind]),('trial',info))
        def chunks():
            return gen.make_table(kind,factor,info,rows)
        h=sha256()
        for packet in chunks():h.update(packet)
        if emit:
            gen.stop()
            gen.write(path,chunks())
        check(h.hexdigest()==gen.old.byteshash(path),'regenerate')
        del rows
    rec=audit.validate(path,kind,want)
    if not restore:
        check(rec['labels']==info['labels'] and rec['rounded']==info['integral'][1],'receipt')
    return dict(regenerated=not restore,**rec)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('kind',choices=tuple(CHECKPOINTS))
    x=p.add_mutually_exclusive_group()
    x.add_argument('--emit',action='store_true')
    x.add_argument('--restore',action='store_true')
    print(json.dumps(run(**vars(p.parse_args())),sort_keys=True))
