"""S88B two-edge audit with fresh reconstruction and portable affine certificates.

Run in research_guard.py after the revised checked 19-step replay:
  python -B -I -S -W error -X utf8 -u lm28/sol213/sign222.py --package DIR --checked DIR/checked-...json
Archives and solver streams are untouched. This is a spot check, not a proof
of the other leaves. cut223.py can verify just the two recorded polynomials.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import sys
from types import ModuleType

P=Path(__file__).resolve()
H=P.parent
NB=H.parents[1]
PINS={
    'signcube31.py':'09c554bd61773497c11ed0448848fe30e4c3df6f3aceb34445777f3eacab0c05',
    'lm28/sol213/cut223.py':'196d59b41944c6ce484cd1ed8fae9cb460f4ea9c67b03efd3a236fd3cf5c3035',
    'lm28/sol213/fan224.py':'51c18c9f05b6cd514701bf5a00f0ceede4845522244f44b63e8d78196b51da20',
}
INVENTORY='c6cb7173370973fccb175549ca7386182ea67f7129e9626cbd9b736edb923817'
CONTRACT='93bf7a348315c0f345856ed2e0d566351613a692ad827662ab924bf8a4f933c8'
TRIAL='f2bfe6fff76c767d789b425e1899333f7ce6f9ec52ee408a14d276d77e6b2159'
FLAGS={'-fsanitize=signed-integer-overflow,shift,integer-divide-by-zero,array-bounds','-fsanitize-trap=all'}
LEVEL=838850
D=1<<56
FLOOR=LEVEL*D//10**6+1
ROWS=361026
AUTO=101619
RETAINED=1730466
SELECTED=ROWS+AUTO
STATS=[8488743,13906,365,8474527,32640918]
PATCHES=[f'f{i:02}.jsonl'for i in range(55)]


def need(ok,why):
    if not ok:raise ValueError(why)


def reviewed(name):
    path=NB/name
    need(path.drive.upper()=='E:' and path.resolve(strict=True)==path,'source location')
    raw=path.read_bytes()
    need(hashlib.sha256(raw).hexdigest()==PINS[name],'changed reviewed source '+name)
    code=raw.decode('utf8')
    if name=='signcube31.py':
        for old,new in [('LEVEL = 838800','LEVEL = '+str(LEVEL)),('rows=335273','rows='+str(ROWS))]:
            need(code.count(old)==1,'unexpected legacy parameters')
            code=code.replace(old,new)
    mod=ModuleType('private_'+path.stem)
    mod.__file__=str(path)
    exec(compile(code,str(path),'exec'),mod.__dict__)
    return mod


base,cut,fan=(reviewed(name)for name in PINS)
need(base.LEVEL==LEVEL and base.D==D==cut.D and base.Q==fan.Q and fan.F2==cut.F2,
     'fixed scales')
same=base.same
sha=base.sha


def inventory(root,rec):
    hashes=base.read_manifest(root,rec)
    need(list(hashes)==sorted(hashes) and len(hashes)==124 and
         sha((''.join(k+'\n' for k in hashes)).encode())==INVENTORY,
         'versioned package inventory')
    need(sha((''.join(h+'  '+k+'\n' for k,h in hashes.items())).encode())==rec['manifest_sha256']
         and hashes['contract66.py']==CONTRACT and hashes['reviewer/twin-fixture36.json']==TRIAL,
         'noncanonical input list or different target')
    return hashes


def controls(rec,n):
    args={7:['traces','--fresh'],11:['traces','patch',LEVEL],14:['--self-test'],
          15:['--fresh','../lower/result.json'],
          16:['--source','../lower','--audit','../lower/traces','--patch','../lower/patch',
              '--guard',base.GUARD,'--level',LEVEL,'--replay','--report','../lower/result.json'],
          17:['--numerator',n],18:['traces','patch',LEVEL]}
    steps=rec['steps']
    need(len(steps)==19 and all(step['name']==base.STEPS[i] and
         same(step.get('args',[]),args.get(i,[])) for i,step in enumerate(steps)),'complete invocation list')
    env=rec['compiler']
    tools=env['binaries']
    need(env['checked_arithmetic']is True and FLAGS<=set(env['flags']) and
         set(tools)=={'engine.dll','multi.dll','extra.dll','second.dll'} and
         len(set(tools.values()))==4 and all(re.fullmatch('[a-f0-9]{64}',v) for v in tools.values())
         and tools['second.dll']==steps[17]['result']['library'],'arithmetic checks')
    bad=steps[18]['result']
    need(type(bad['rejected'])is int and bad['rejected']==len(bad['details'])==26 and
         bad['details'][-1][0]=='full replay float alias','negative suite')
    need(same(steps[12]['result']['sign_tests'],112) and
         same(steps[13]['result']['rejected'],12) and same(steps[13]['result']['positive'],3),
         'edge controls')


def samples(rec,release,original,accepted,joins,hashes):
    chosen,main=base.sample_cases(rec,release,original)
    n=release['numerator']
    controls(rec,n)
    proof={name:hashes['lower/patch/'+name]for name in PATCHES}
    steps=rec['steps']
    audit,edge,walk,direct=(steps[i]['result']for i in (8,12,16,17))
    need(same(accepted['patches'],proof) and same(walk['patches'],proof) and
         same(original['inputs']['patches'],proof) and
         same(joins['hashes'],list(proof.values())) and same(joins['rows'],ROWS),'original patch sources')
    hits=joins['hits']
    need('0'in hits and all(re.fullmatch('0|[1-9]|1[0-5]',j)and type(v)is int and v>=0
                            for j,v in hits.items()) and sum(hits.values())==ROWS,'round counters')
    for name,path in (('primary','lower/original.json'),('joins','lower/joins.json'),
                      ('cutoff','frame/cutoff66.json'),('direct','evidence/direct.json'),
                      ('compiler','evidence/compiler.json'),('frontier','evidence/frontier.json')):
        need(accepted[name]==hashes[path],'stage manifest '+name)
    first=(10**14*n-1)//D
    need(same([accepted[k] for k in ('target','guard','denominator','numerator','actual_primary',
                                    'numerical_proof_rows','strict_1e14')],
              [LEVEL,base.GUARD,D,n,n,ROWS,first]) and same(rec['strict_1e14'],first),'stage claim')
    for body in (main,original):
        number=body['verified_numerator']
        need(same([body[k] for k in ('target','domain','twice_den','retained','original_subthreshold',
                                    'additional','minimum_uniform','strict_1e14')],
                  [LEVEL,base.DOMAIN,D,RETAINED,SELECTED,ROWS,FLOOR,(10**14*number-1)//D])
             and same(body['counts']['automatic'],AUTO) and
             all(type(body[k])is int for k in ('raw_min','min_patch','verified_numerator'))
             and number==min(body['raw_min'],body['min_patch']),'primary arithmetic chain')
    need(same([audit['screened'],audit['unresolved'],audit['counts'],audit['cert'],
              audit['twice_denominator'],direct['counts'],direct['extra']],
              [RETAINED+SELECTED,0,STATS,base.DOMAIN,D,STATS,ROWS]) and len(audit['blocks'])==55,
         'raw and direct totals')
    need(walk['numerical_replay']is True and walk['production_report_matches']is True and
         same(walk['blocks'],list(range(55))) and same(walk['counts']['automatic'],AUTO)
         and same(walk['guard'],base.GUARD) and
         all(same(walk[k],main[k])for k in ('audit_digest','raw_min','min_patch','retained',
                      'original_subthreshold','additional','target','verified_numerator')),
         'independent traversal')
    # Direct may use a different number of automatic replacements. Its
    # complete traversal, ordered patch count and actual numerator are bound.
    old=next(r for r in edge['checked'] if r['case']=='repeated trial')
    need(same([old[k]for k in ('block','leaf','op','trial','requested_numerator')],
              [36,7506,'B',17,838500*D//10**6+1]) and old['python_numerator']>=old['requested_numerator'],
         'historical repeated-slot control')
    return chosen,main


def compare_area(edge,catalog,slots,box,raw,row):
    # The old Gray walk is still complete. In parallel algebraic terms,
    # reconstruct the coefficient table again by rectangular differences.
    fresh,counts=fan.rebuild(catalog,slots,box,raw,row['op']=='B',edge.sc)
    report=base.check_area(edge,catalog,slots,box,raw,row)
    need(same(fresh,report['coefficients']) and
         all(same(report[k],counts[k])for k in ('columns','inserts','total_weight')),
         'independent finite differences disagree')
    report['rebuild224']=counts
    report['certificate223']=cut.propose(fresh,report['exhaustive'])
    report['coverage223']=cut.check_case(report)
    return report


def witnesses(root,hashes,main,chosen,code):
    # Clone only this wrapper's globals, leaving the frozen helper intact.
    from types import FunctionType
    old=base.witnesses
    fn=FunctionType(old.__code__,dict(old.__globals__,check_area=compare_area))
    return fn(root,hashes,main,chosen,code)


def check(root,checked):
    need(sys.dont_write_bytecode and sys.flags.isolated and sys.flags.no_site and __debug__,
         'run with python -B -I -S -W error -X utf8')
    root=root.resolve(strict=True)
    checked=checked.resolve(strict=True)
    need(root.drive.upper()=='E:' and checked.parent==root and
         re.fullmatch(r'checked-[0-9]{8}T[0-9]{12}Z\.json',checked.name),
         'select the original E-drive package and the fresh receipt')
    raw=checked.read_bytes()
    rec=base.strict_json(raw)
    hashes=inventory(root,rec)
    def get(key):
        return base.strict_json(base.read_bound(root,hashes,key))
    chosen,main=samples(rec,get('release.json'),get('lower/original.json'),
                        get('evidence/accepted66.json'),get('lower/joins.json'),hashes)
    key=base.file_hash(P)
    with base.modules(root,hashes) as code:
        proofs=witnesses(root,hashes,main,chosen,code)
    need(raw==checked.read_bytes() and hashes==inventory(root,rec) and
         key==base.file_hash(P) and all(base.file_hash(NB/k)==v for k,v in PINS.items()),
         'changed proof source or receipt')
    doc=dict(status='PASS',scope='retained and patch minima only',target=LEVEL,
             package=root.name,checked=checked.name,checked_sha256=sha(raw),
             manifest_sha256=rec['manifest_sha256'],certificate_sha256=base.DOMAIN,
             published_numerator=rec['verified_numerator'],primary_numerator=main['verified_numerator'],
             denominator=D,checker_sha256=key,source_sha256=base.CODE,helpers=PINS,
             rows=ROWS,automatic=AUTO,checked_cases=proofs,
             total_assignments=sum(r['exhaustive']['visited']for r in proofs.values()))
    cut.summaries(doc)
    base.stop()
    return doc


def main():
    args=argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    args.add_argument('--package',type=Path,required=True)
    args.add_argument('--checked',type=Path,required=True)
    opt=args.parse_args()
    start=base.now()
    doc=check(opt.package,opt.checked)
    print(json.dumps(dict(doc,start_utc=start,end_utc=base.now()),indent=2,sort_keys=True))


if __name__=='__main__':main()
