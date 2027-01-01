"""Check the angular/price certificates and compare the two full tables."""
from pathlib import Path
from hashlib import sha256
import sys,json,os

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
import replay33 as r
import replay213 as rp
from replay33 import need,blob,fields

SOL={
    "contact214/WIDE218.zh.md": "6a2634c792bc2c44267d9abf395c6c4e1f9404cc8fa96f1e43873ce8e359c677",
    "contact214/test218.py": "33937e8c5b115beb9c3f3900cefeb0052260858b47e6ddd95d4c9fa94d1615de",
    "contact214/audit218.py": "a2795e8255d4bda6ad5fbbeb34046fd1c0b8aa85df671a5e0a2bb54e3aff30c3",
    "contact214/proof218.json": "462121fa089f27205416f44b57d169b9a3dca0c11279a9f50b715b04e85097f2",
    "terra213/JOINT218.zh.md": "b0e5c33960045b416990aba579df77ecd4ae4437f4b0115bf740293e7ec5084a"
}


def joint(upper,nb,documents):
    for key,pin in SOL.items():
        rp.checked(nb/key,pin)
    sys.path.insert(0,str(nb/'contact214'))
    import test218 as angle
    need(Path(angle.__file__).resolve()==nb/'contact214'/'test218.py','audit source')
    report=angle.run(upper)
    data=json.loads((nb/'contact214'/'proof218.json').read_bytes(),object_pairs_hook=fields)
    need(report['status']=='PASS' and json.loads(blob(report))==data,'new angular report')
    need(len(report['rejected'])==19 and report['points']==22 and report['legacy_points']==22,
         'angle controls')
    labels=list(range(179,201))
    need(sorted(report['independent_rows'])==labels,'independent labels')
    rows=[[i,*report['first_rows'][i]] for i in labels]
    for i,*values in rows:
        independent=report['independent_rows'][i]
        need(all(a<=b for a,b in zip(values,independent[:5],strict=True))
             and independent[5]>0,'independent branches')
    for proof in documents:
        need(proof['version']==218 and proof['wide']['rows']==rows,'matrix mismatch')
        need(proof['sharp']['line']==[-38884390443977507251585491,92140109506122851777431017,
                                      51967195144614461896017867],'real endpoint usage')
    print('SECOND ANGULAR CHECK PASS',len(rows),'DIRECTIONS',
          4*len(rows),'BRANCHES',len(report['rejected']),'REJECTIONS',flush=True)


def main():
    r.check_env()
    report=r.integrity(rp)
    v=report['version']
    if v==218:
        upper=ROOT/'Upper255'
        documents=[json.loads((upper/'terra213'/r.record(v,m)).read_bytes(),object_pairs_hook=fields)
                   for m in ('compact','dense')]
        rp.stop()
        joint(upper,upper,documents)
    r.main()
    print('CERTIFICATES PASS',v,report['compact']['rows'],report['dense']['rows'],
          report['dense']['strict'],flush=True)


if __name__=='__main__':
    main()
