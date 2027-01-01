"""Check a one-line replacement against the frozen 108 source polygons."""
import sys, argparse, hashlib, json
from pathlib import Path
H=Path(__file__).resolve().parent
sys.path.insert(0,str(H))
import chord152 as V

SOURCES={
    'compact':(499,'0e31327fffb72cc5f8b1af53bedb5d3a1a997854d55f153f38717d10958cfa7d',
               '.844077979457279'),
    'dense':(45178,'f2e3af8c13e25bae7e8608fed8c55b9761b786e69fe448e58a388898761cdfae',
             '.84407797569'),
}


def run(variant,create=False):
    n,digest,goal=SOURCES[variant]
    src=H/(variant+'108.json')
    dst=H/(variant+'152.json')
    raw=src.read_bytes()
    V.check(hashlib.sha256(raw).hexdigest()==digest,'source digest')
    doc=json.loads(raw)
    del raw
    V.check(len(doc['lines'])==n,'preset count')
    V.run_geometry()
    base=V.checks()
    if create:
        result=V.build(doc)
        V.proof(doc,result,goal)
        with dst.open('x',encoding='utf8',newline='\n') as f:
            json.dump(result,f,sort_keys=True,separators=(',',':'))
            f.write('\n')
        del result
    trial=json.loads(dst.read_bytes())
    C=V.proof(doc,trial,goal)
    return dict(status='PASS',source=digest,file=hashlib.sha256(dst.read_bytes()).hexdigest(),
                threshold=goal,checks=len(base),negative=V.controls(doc,trial),**C)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('variant',choices=list(SOURCES))
    p.add_argument('--create',action='store_true')
    c=p.parse_args()
    print(json.dumps(run(c.variant,c.create),sort_keys=True))
