"""Recheck the 55 group summaries and two extremal sign-polynomial certificates.
This never asserts that it has recomputed the geometrical witnesses of the other leaves.
"""
import argparse,copy,json,sys
from hashlib import sha256
from pathlib import Path
from fractions import Fraction
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
sys.path.insert(0,str(HERE/'lm28'/'sol213'))
import h9report33 as h9
import cut223
from h9report33 import need,sha

DEN=1<<56
PATCH='minimum on patch'
RAW='minimum retained'
LOG='h9report33a.log'
GROUP_CHECK='f1e1cecf995666f5143db1028595473d4f71868d66b5c2bc06c7df590bebb533'
MASTER='6272fd66a04a7a65626047742e77b5cc9dd26a4122803c520fe554933d704c03'
DOMAIN=h9.DOMAIN
MIN=h9.N0

def entries(root):
    records={}
    for line in (root/'MANIFEST.sha256').read_text(encoding='utf8').splitlines():
        dig,k=line.split('  ',1)
        need(k not in records and all(x not in ('','.','..') for x in k.split('/')) and ':'not in k
             and '\\' not in k and len(dig)==64,'invalid file')
        records[k]=dig
    actual={p.relative_to(root).as_posix() for p in root.rglob('*') if p.is_file()}
    need(actual==set(records)|{'MANIFEST.sha256'},'coverage of local files')
    for k,pin in records.items():
        f=root/k
        need(not f.is_symlink() and f.resolve(strict=True)==f and sha(f.read_bytes())==pin,'local digest')
    return records

def read(root,work):
    if not work:entries(root)
    report=h9.report(root/('lm28/side88/runs/S88BL838850' if work else 'seals'),root/'scan32a.log',root/'main33a.log')
    a=(root/LOG).read_bytes()
    need(sha(a)==GROUP_CHECK and h9.decode(a)==h9.decode(json.dumps(report)),'H9 accounting')
    raw=(root/'sign33a.log').read_bytes()
    sign=cut223.read(raw)
    s=cut223.read((root/'cut33a.log').read_bytes())
    need(s['source']==sha(raw) and s['status']=='PASS','integer certificate')
    need(sha((root/'lm28/sol213/sign222.py').read_bytes())==sign['checker_sha256'],'sign checker')
    need(set(sign['helpers'])=={'signcube31.py','lm28/sol213/cut223.py','lm28/sol213/fan224.py'} and
         all(sha((root/k).read_bytes())==v for k,v in sign['helpers'].items()),'helpers')
    return report,sign,s

def joins(rec,sign,cut):
    n=sign['published_numerator']
    need(type(n)is int and type(sign['primary_numerator'])is int and MIN<=n<=sign['primary_numerator'] and
         sign['status']=='PASS' and sign['denominator']==DEN and sign['target']==838850 and
         sign['certificate_sha256']==DOMAIN and rec['pending']==0 and rec['closed']==55,'uniform target')
    need((sign['rows'],sign['automatic'])==(rec['tally']['rows'],rec['tally']['auto']),'accounting')
    cases=sign['checked_cases']
    need(set(cases)=={PATCH,RAW} and cut['cases']=={k:x['coverage223'] for k,x in cases.items()},
         'case identity')
    fields={}
    for k,r in cases.items():
        q=r['python_numerator']
        need(type(q)is type(r['requested_numerator'])is int and q>=r['requested_numerator']>=n and r['case']==k and 0<=r['block']<55,'polynomial lower bound')
        need(r['divisor']==r['total_weight']*(200*(1<<55)*(1<<256))**2 and r['divisor']>0,'scale')
        need(divmod(r['reference_minimum']*(1<<55),r['divisor'])==(q,r['remainder']),'exact division')
        fields[k]=(r['requested_numerator'],q,r['block'],r['leaf'])
    need(sign['primary_numerator']==min(row[0]for row in fields.values()),'minimum')
    return fields

def link_package(root,sign,rec):
    name=sign['checked']
    need(name==Path(name).name and name.startswith('checked-') and name.endswith('.json'),'receipt name')
    raw=(root/'SHA256SUMS.txt').read_bytes()
    proof=(root/name).read_bytes()
    need(sign['manifest_sha256']==sha(raw)==MASTER and sign['checked_sha256']==sha(proof),
         'main package signature')
    pinned={k:d for d,k in (row.split('  ',1) for row in raw.decode('utf8').splitlines())}
    need(len(pinned)==124 and pinned['lower/dominio_838300.h8c']==DOMAIN,'main inventory')
    def read(f):
        blob=(root/f).read_bytes()
        need(sha(blob)==pinned[f],('main file',f))
        return json.loads(blob)
    receipt=json.loads(proof)
    release=read('release.json')
    t=read('lower/original.json')
    j=read('lower/joins.json')
    accepted=read('evidence/accepted66.json')
    n=sign['published_numerator']
    need(n==release['numerator']==receipt['verified_numerator']==t['verified_numerator']==accepted['numerator'] and
         release['certificate_sha256']==DOMAIN and release['denominator']==receipt['denominator']==DEN and
         receipt['manifest_sha256']==sign['manifest_sha256'] and len(receipt['steps'])==19 and
         receipt['compiler']['checked_arithmetic'] is True,'main package')
    fresh=receipt['steps'][11]['result']
    keys=['f%02d.jsonl'%i for i in range(55)]
    patches={k:pinned['lower/patch/'+k] for k in keys}
    need(j['hashes']==[patches[k] for k in keys] and
         patches==t['inputs']['patches']==accepted['patches']==fresh['inputs']['patches']
         ==receipt['steps'][16]['result']['patches'],'patch identity')
    need(fresh['verified_numerator']==sign['primary_numerator']==receipt['primary_numerator'] and
         n==receipt['direct_numerator']==min(t['min_patch'],t['raw_min']),'reported threshold')
    need(sign['checked_cases'][PATCH]['requested_numerator']==fresh['min_patch'] and
         sign['checked_cases'][RAW]['requested_numerator']==fresh['raw_min'] and t['domain']==DOMAIN,'main minima')
    for key,indices in [(PATCH,'where'),(RAW,'raw_arg')]:
        e=sign['checked_cases'][key]
        need(fresh[indices]==[e['block'],e['leaf']]+([e['depth']] if key==PATCH else []),'leaf identity')
        [a]=[u for u in receipt['steps'][12]['result']['checked'] if u['case']==key]
        need(all(a[s]==e[s] for s in ('block','leaf','depth','op','trial','columns','inserts',
             'requested_numerator','python_numerator')) and a['sha256']==e['witness_sha256']
             and a['sign_nodes']==e['reference_search_nodes']
             and e['patch_file_sha256']==patches[keys[e['block']]],'witness receipt')
    need([j['hits'].get(str(i),0) for i in range(10)]==rec['hits'] and
         j['rows']==sign['rows']==t['additional'],'phase alignment')
    return name

def negative(report,sign,cut):
    trials=[(0,('pending',),1,'uniform target'),(1,('target',),838800,'uniform target'),
            (1,('denominator',),DEN//2,'uniform target'),(1,('rows',),0,'accounting'),
            (1,('automatic',),0,'accounting'),(2,('cases',),{},'case identity'),
            (1,('checked_cases',RAW,'python_numerator'),MIN-1,'polynomial lower bound'),
            (1,('checked_cases',PATCH,'case'),RAW,'polynomial lower bound'),
            (1,('checked_cases',PATCH,'divisor'),0,'scale'),
            (1,('checked_cases',RAW,'remainder'),-1,'exact division')]
    for i,ks,v,err in trials:
        docs=copy.deepcopy((report,sign,cut))
        obj=docs[i]
        for k in ks[:-1]:obj=obj[k]
        obj[ks[-1]]=v
        try:joins(*docs)
        except ValueError as ex:need(ex.args[0]==err,('wrong rejection',ex.args,err))
        else:raise ValueError(('accepted',ks))
    failures=len(trials)
    for x in sign['checked_cases'].values():
        for kp,bad in [(('exhaustive','visited'),0),(('exhaustive','minimum'),x['reference_minimum']+1),
                        (('certificate223','method'),'bad'),(('certificate223','tree'),[])]:
            sample=copy.deepcopy(x)
            sample[kp[0]][kp[1]]=bad
            try:cut223.check_case(sample)
            except ValueError:failures+=1
            else:raise ValueError(('accepted polynomial change',kp))
    return failures

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--package',type=Path,help='main 0.838850 bundle to match')
    p.add_argument('--work',action='store_true',help='prepackaging layout, internal use')
    a=p.parse_args()
    need(sys.flags.isolated and sys.flags.no_site and sys.dont_write_bytecode and sys.version_info>=(3,11),'Python invocation')
    rec,sign,cut=read(HERE,a.work)
    fields=joins(rec,sign,cut)
    cover=cut223.summaries(sign)
    need(cut['cases']==cover,'independent cover')
    base=a.package.resolve(strict=True) if a.package else HERE/'receipts'
    source=link_package(base,sign,rec)
    n=sign['published_numerator']
    need(Fraction(n,DEN)>Fraction(838850,1000000),'strict comparison')
    print(json.dumps(dict(status='PASS',scope='H9 reconciliation and two polynomials',h9=rec['closed'],
         rows=rec['tally']['rows'],cases=fields,covered=sign['total_assignments'],n=n,den=DEN,
         margin=n*10**6-838850*DEN,group_controls=rec['rejected'],other_controls=negative(rec,sign,cut),
         receipt=source),sort_keys=True))

if __name__=='__main__':main()
