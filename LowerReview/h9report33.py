"""Portable reconciliation of the 55 sealed S88B group reports.
Receipts only. This is complementary to replay of the actual geometric proof.
"""
from pathlib import Path
from hashlib import sha256
from collections import Counter
from copy import deepcopy
import json,sys,argparse

HERE=Path(__file__).resolve().parent
ARCHIVE='1a2c9d24ff6cebf13b561021726364c89d5d663d65324003ac57a2de258a7792'
SCAN='8b071e10d128106a09289e8f0b4ee9f2c07957799b97df0f8dfde3b33284c32f'
DOMAIN='f2070928b27abbf47914b42616c95200bd1b72deb307df1422796c2ed982ee37'
MAIN='a13e1bec47eb8285c2b5d4888d4c19c6cb11e98774167bd9f89691ac8a859f2c'
N0=838850*2**56//10**6+1
ORDER=[0,15,12,19,1,2,21,3]
LONG={34,41,44,49,53,54,46,47,22,*ORDER}

def need(v,why):
    if not v:raise ValueError(why)

def sha(raw):
    return sha256(raw).hexdigest()

def decode(raw):
    def fields(seq):
        d=dict(seq)
        need(len(d)==len(seq),'duplicate key')
        return d
    def no(s):
        raise ValueError(('non-integer',s))
    return json.loads(raw,parse_float=no,parse_constant=no,object_pairs_hook=fields)

def receipt(tag,summary,expected):
    need(summary['block']==tag and summary['level']==838850 and summary['floor']==N0,'group identity')
    stages=summary['stages']
    need(len(stages)==(10 if tag in LONG else 1),'number of phases')
    count=stages[0]['done']
    need(expected['i']==tag and summary['selected']==expected['selected']==count+expected['auto']
        and count==expected['rows'],'projection')
    todo=count
    for j,item in enumerate(stages):
        need(item['stage']==j and item['done']==todo,'stage order')
        need(type(item['pending'])is type(item['proved'])is int and min(item['proved'],item['pending'])>=0
            and todo==item['proved']+item['pending'],'addition')
        todo=item['pending']
        need(all(len(item[key])==64 and bytes.fromhex(item[key]) for key in ('receipt','digest')),'phase pin')
        n=item['second_min']
        need(n is None or type(n)is int and n>=N0,'phase minimum')
    need(summary['pending']==todo==0,'open')
    p=Counter(summary['primary_counts'])
    need(set(p)<=set('W D link seventh simultaneous split'.split()) and
         all(type(n)is int and n>=0 for n in p.values()),'counters')
    need(count+p['split']==p['W']+p['D']+p['link'],'binary forest')
    lo,hi=summary['primary_min'],summary['second_min']
    need(all((n is None if count==0 else type(n)is int and n>=N0) for n in (lo,hi)),'minimum')
    need(hi==min((r['second_min']for r in stages if r['second_min'] is not None),default=None),'second minimum')
    return dict(i=tag,selected=summary['selected'],rows=count,auto=expected['auto'],
                pending=[x['pending']for x in stages],hits=[x['proved']for x in stages],
                primary_min=lo,second_min=hi,primary_counts=p)

def read(direct,scanpath,main):
    a=scanpath.read_bytes()
    need(sha(a)==SCAN,'projection digest')
    scan=decode(a)
    need(scan['domain']==DOMAIN and scan['totals']['838850']=={'auto':101619,'rows':361026,'selected':462645},
         'projection inputs')
    b=scan['groups']['838850']
    need(len(b)==55,'size')
    raw={str(i):(direct/('b%02d.h9.audit.json'%i)).read_bytes()for i in range(55)}
    seals={k:sha(v) for k,v in raw.items()}
    material=(json.dumps(seals,sort_keys=True,separators=(',',':'))+'\n').encode()
    need(sha(material)==ARCHIVE,'sealed reports')
    groups=[decode(raw[str(i)])for i in range(55)]
    need(len({x['second_dll']for x in groups})==1,'secondary implementation')
    rows=[receipt(i,x,b[i])for i,x in enumerate(groups)]
    log=main.read_bytes()
    need(sha(log)==MAIN,'main series digest')
    events=[json.loads(x) for x in log.splitlines() if x.startswith(b'{')]
    need(events[0]['blocks']==ORDER and events[0]['through']==9 and events[-1]['event']=='complete'
         and events[-1]['count']==8 and events[-1]['pending']=={},'first and last')
    ok=[x for x in events if x.get('event')=='result']
    need([x['block']for x in ok]==ORDER,'block order')
    for event in ok:
        i=event['block']
        need(event['pending']==0 and event['stages']==10 and event['audited']==9
             and event['audit']==seals[str(i)],'main report')
        part=[x for x in events if x.get('block')==i and 'stage'in x and 'pending'in x and 'done'in x]
        need([x['stage']for x in part]==list(range(1,10)),'block history')
        for x,t in zip(part,groups[i]['stages'][1:],strict=True):
            need(all(k not in x or x[k]==t[k]for k in ('done','pending','digest')),'agreement')
    return groups,b,rows,seals

def controls(groups,b):
    i=0
    tests=[(('floor',),N0-1,'group identity'),(('level',),838800,'group identity'),
       (('block',),2,'group identity'),(('selected',),0,'projection'),
       (('stages',3,'stage'),4,'stage order'),(('stages',1,'done'),10,'stage order'),
       (('stages',4,'pending'),0,'addition'),(('stages',8,'proved'),3,'addition'),
       (('pending',),1,'open'),(('primary_min',),N0-1,'minimum'),
       (('stages',5,'second_min'),N0-1,'phase minimum'),(('second_min',),N0,'second minimum'),
       (('stages',2,'receipt'),'','phase pin'),(('primary_counts','split'),0,'binary forest'),
       (('primary_counts','W'),-1,'counters'),(('stages',),groups[0]['stages'][:-1],'number of phases')]
    for keys,value,err in tests:
        t=deepcopy(groups[i])
        d=t
        for k in keys[:-1]:d=d[k]
        d[keys[-1]]=value
        try:receipt(i,t,b[i])
        except ValueError as ex:need(ex.args[0]==err,('wrong reason',err,ex.args))
        else:raise ValueError(('missed',keys))
    return len(tests)

def report(folder,scanpath,main):
    groups,b,rows,seals=read(folder,scanpath,main)
    tally={k:sum(x[k]for x in rows)for k in ('selected','auto','rows')}
    hits=[sum(x['hits'][i]for x in rows if i<len(x['hits']))for i in range(10)]
    trees=sum((Counter(x['primary_counts'])for x in rows),Counter())
    low={k:min((x[k],x['i'])for x in rows if x[k]is not None)
         for k in ('primary_min','second_min')}
    need(tally==dict(selected=462645,rows=361026,auto=101619)
         and sum(hits)==361026==trees['W']+trees['D']+trees['link']-trees['split'],'global count')
    need(N0==60445512758715850 and 10**6*N0-838850*2**56==886400,'integer target')
    rejected=controls(groups,b)
    return dict(status='PASS',scope='group accounting, no geometric replay',digests=seals,
                n0=N0,manifest=ARCHIVE,scan=SCAN,main=MAIN,order=ORDER,hits=hits,groups=rows,
                minima=low,tally=tally,trees=trees,rejected=rejected,
                no_patch=sum(r['rows']==0 for r in rows),closed=55,pending=0)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--work',action='store_true',help='read original run, before packaging')
    a=p.parse_args()
    if a.work:
        folder=HERE/'lm28/side88/runs/S88BL838850'
    else:folder=HERE/'seals'
    print(json.dumps(report(folder,HERE/'scan32a.log',HERE/'main33a.log'),
                     separators=(',',':'),sort_keys=True))
if __name__=='__main__':main()
