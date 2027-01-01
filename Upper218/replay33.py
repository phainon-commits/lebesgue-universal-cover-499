"""Recompute the chosen upper bound from sealed data. Python 3.11+, stdlib."""
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
import argparse, sys, os, json, gc, subprocess

ROOT=Path(__file__).resolve().parent
PARENT213='210be4746dcb38a028a50b600e0e74a6ba907e3a5a165ab7dc70fceec23f2a6c'
REPLAYER='c3e81e489a55f3683a6a24669a2e2907f15b2594ea1c2f1c410ed2661f1f704f'
REPORT='proof33.json'
MAN='MANIFEST.sha256'
COMMON={
    "terra213/cap216.py": "ac10f0acb3c245b5dd5c1d3ebb0da68a9b3e177260fda96532478cb88883139d",
    "terra213/cap216.json": "41a9aa7d45ab4b11bc0f8cf71849934118837acd20d28714973d4fd01d5734e3",
    "terra213/merge216.py": "40034d73882d749e725a9d8c60d7770cca2d5429fad793bfc046a9bc4065e21d",
    "terra213/joined216.json": "14f592c7e05b51c6c06ba9b693567f560fe73717de421d80b8d61eb9d23193c4",
    "terra213/audit216.json": "c84d594a9d4f465b416e3a9baace4175d6d37993df221b4d5d16b769430f1292",
    "terra213/RIGHT216.zh.md": "2cc1f091f047d208361f74ee00e684166628c15a336eed32599fcb5e02696704",
    "terra213/merge217.py": "3d80de3648b70035a3b79067eaf05d088574477dcdc6a27ad24254243c1a9890",
    "terra213/joined217.json": "efaf5606fc7deea574195d59b2980f6e857aa763c69fb2c0c90c04d264f34b54",
    "terra213/audit217.json": "fb3a06018a98336c6ea824c32ee6ff828ec159e61e9919e71e9bbab938198e4c",
    "terra213/ENDPOINT217.zh.md": "16635279dcc34073acdd6b9adb0cdae2afee76b1c2d983f3ee2fa493650c584a",
    "contact214/endpoint214.py": "3c6d56fd0c5d22ec545e1020c2058c35182b5e1a9104cdb1432b8148f5b53835",
    "contact214/endpoint215.py": "24e66750e9d2dee2315bbe94b1ae73711b54b133fe9ba651b1a38ee8bb57ad31",
    "contact214/ENDPOINT214.zh.md": "2e4aac1e6f28820e3dce234a67b3574285715b733d4eb388ee125511be00441c",
    "contact214/ENDPOINT215.zh.md": "5cf6c85666b45ea3e7321859c1eb08ba7e430990c54010fbf75e6c02cbb262c9",
    "contact214/extra214.py": "90e13a44723cdcc1b0c9a92582ab8d4f0fb6196e11591e3e026819fae8545038",
    "contact214/EXTRA214.zh.md": "c1847877ffd0b45edbe3c519292b75625739d6abb4e70cd78b503b6d689ffeea"
}
ADDITIONAL={
    "terra213/merge218.py": "259a25fad3997177fd2b02dfd16f7e8f62205cd2711ace19e8b6d66753e788d6",
    "contact214/wide218.py": "7d99144c096b4284ed98b8d925ed8f5554c92d0e202a38f3157e80d2d3dc9457"
}
CASES={
    217:(726,23,'efaf5606fc7deea574195d59b2980f6e857aa763c69fb2c0c90c04d264f34b54'),
    218:(746,34,'6dff0a282d9aa13a2b35da31df8ca91b235da44438c0f4de895bf73a146d5e45'),
}


def need(ok,msg):
    if not ok:
        raise ValueError(msg)


def pins(v):
    need(type(v) is int and v in CASES,'unsupported proof')
    return COMMON | (ADDITIONAL if v==218 else {})


def fields(pairs):
    d=dict(pairs)
    need(len(d)==len(pairs),'duplicate key')
    return d


def blob(doc):
    return (json.dumps(doc,sort_keys=True,ensure_ascii=True,indent=2)+'\n').encode()


def compact(v,mode):
    return ('joined' if mode=='compact' else 'dense')+str(v)+'.json'


def record(v,mode):
    return ('audit' if mode=='compact' else 'auditDense')+str(v)+'.json'


def decimal_upper(x):
    # Strictly greater than x even if x has a short terminating expansion.
    n=int(Q(x)*10**15)+1
    need(0<n<10**15,'decimal scale')
    return '0.'+str(n).zfill(15)


def check_env():
    need(sys.version_info>=(3,11) and sys.flags.isolated and sys.flags.no_site
         and sys.dont_write_bytecode,'Python 3.11+ -B -I -S')
    need(sha256((ROOT/'replay213.py').read_bytes()).hexdigest()==REPLAYER,'replay213')


def load(v,nb):
    sys.path.insert(0,str(nb/'terra213'))
    if v==218:
        import merge218 as t
    elif v==217:
        import merge217 as t
    else:
        raise ValueError('version')
    need(Path(t.__file__).resolve()==nb/'terra213'/('merge'+str(v)+'.py'),'module location')
    return t


def test(t,q,doc,raw,mode,v,rp):
    # In --read mode each row is checked from its tag, without reconstructing
    # the hull. The third area sum uses -y dx and separately checks orientation.
    n,ntest,compact_hash=CASES[v]
    proof=q.validate(doc)
    lo,hi=rp.independent(doc)
    low,high=map(Q,(proof['lower'],proof['upper']))
    families=proof['families']
    need(proof['version']==v==doc['version'] and proof['mode']==mode==doc['source']
         and proof['status']=='PASS' and proof['rows']==doc['count'],'header')
    need(proof['anchors']==2 and proof['prices']==135
         and len(proof['negative'])==ntest and len(proof['core']['rejected'])==9,'control counts')
    need(proof['endpoint']['counts']['tried']==1210 and families['top217']==1
         and proof['core']['ordinary']['checked']==3888
         and proof['core']['transfer']['checked']==245
         and proof['core']['belt']['checked']==1120,'support counts')
    need(raw==t.m.canonical(doc)+b'\n','canonical bytes')
    digest=sha256(raw).hexdigest()
    need(proof['digest_without_newline']==sha256(raw[:-1]).hexdigest(),'digest')
    need(low<=lo<=hi<=high<q.goal,'area interval')
    if mode=='compact':
        need(digest==compact_hash and doc['count']==n and proof['pairs']==n*n,
             'compact identity')
    else:
        need(mode=='dense' and doc['count']>20000 and proof['pairs']==0,'dense identity')
    if v==218:
        need(proof['wide']['tested']==22 and families['g218']>0,'wide rows')
        need(len(proof['wide']['rows'])==22,'independent columns')
    else:
        need('g218' not in families and 'wide' not in proof,'217 only')
    data=dict(rows=doc['count'],lower=proof['lower'],upper=proof['upper'],
              strict=decimal_upper(high),third=[str(lo),str(hi)],sha256=digest,
              pairs=proof['pairs'],negative=ntest,price_negative=9,
              families=dict(families),canonical_report=sha256(blob(proof)).hexdigest())
    return proof,data


def integrity(rp):
    book=rp.entries((ROOT/MAN).read_bytes())
    base=rp.entries(rp.checked(ROOT/'PARENT213.sha256',PARENT213))
    need(len(base)==143,'parent count')
    for k,pin in base.items():
        key='README213.md' if k=='README.md' else k
        need(book[key]==pin,('parent',key))
    for k,pin in book.items():
        path=(ROOT/k).resolve(strict=True)
        need(path.is_relative_to(ROOT),'package path')
        rp.checked(path,pin)
    report=json.loads((ROOT/REPORT).read_bytes(),object_pairs_hook=fields)
    v=report['version']
    need(report['status']=='PASS' and report['parent_sha256']==PARENT213,'receipt')
    for k,pin in pins(v).items():
        need(book['Upper255/'+k]==pin,('increment',k))
    for k in ('README.md','README213.md','PARENT213.sha256',REPORT,
              'replay213.py','replay33.py'):
        need(k in book,('missing',k))
    for mode in ('compact','dense'):
        for f in (compact(v,mode),record(v,mode)):
            need('Upper255/terra213/'+f in book,('missing table',f))
    if v==218:
        for k in ('contact214/WIDE218.zh.md','terra213/JOINT218.zh.md'):
            need('Upper255/'+k in book,('missing proof',k))
    print('INTEGRITY PASS',len(book),'PARENT 213 PASS',len(base),flush=True)
    return report


def replay(t,upper,rp,v,mode,rebuild):
    directory=upper/'terra213'
    raw=(directory/compact(v,mode)).read_bytes()
    doc=json.loads(raw,object_pairs_hook=fields)
    q=t.Proof(upper,mode)
    proof,data=test(t,q,doc,raw,mode,v,rp)
    stored=json.loads((directory/record(v,mode)).read_bytes(),object_pairs_hook=fields)
    need(blob(proof)==blob(stored),'full report')
    if rebuild:
        rp.stop()
        need(t.m.canonical(q.construct())+b'\n'==raw,'regeneration')
    print(json.dumps(dict(mode=mode,status='PASS',rebuilt=rebuild,**data),
                     sort_keys=True),flush=True)
    return data


def main():
    check_env()
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--rebuild',action='store_true')
    p.add_argument('--parents',action='store_true')
    args=p.parse_args()
    sys.path.insert(0,str(ROOT))
    import replay213 as rp
    report=integrity(rp)
    v=report['version']
    upper=ROOT/'Upper255'
    if args.parents:
        for stage in ('parents','fixed','adaptive','compact','dense'):
            rp.stop()
            subprocess.run(rp.PY+['verify.py',stage],cwd=upper,check=True)
        integrity(rp)
    t=load(v,upper)
    for mode in ('compact','dense'):
        rp.stop()
        data=replay(t,upper,rp,v,mode,args.rebuild)
        need(blob(data)==blob(report[mode]),('receipt mismatch',mode))
        gc.collect()
    need(Q(report['dense']['upper'])<Q(report['compact']['lower']),'strict improvement')
    print('REPLAY PASS','version='+str(v),'parents_recomputed='+str(args.parents),
          'regenerated='+str(args.rebuild),flush=True)


if __name__=='__main__':
    main()
