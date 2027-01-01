"""Reconcile independent reports with their public inputs. No geometry is assumed checked here."""
from fractions import Fraction
from pathlib import Path
import hashlib,sys,json,copy
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'tools'))
from unpack_lower import require,index,digest,manifest

def read(p):
    return json.loads(p.read_bytes())

def cross(history,totals,joins):
    groups=history['groups']
    require([row['i']for row in groups]==list(range(55)),'indices')
    require(all(row['pending'][-1]==0 and row['selected']==row['rows']+row['auto'] and
                row['rows']==sum(row['hits']) for row in groups),'unfinished')
    require({str(row['i']):row['rows'] for row in groups}==totals['rows_by_group'],'per group')
    require(sum(row['rows']==0 for row in groups)==24,'empty streams')
    stages=[sum(r['hits'][i] for r in groups if len(r['hits'])>i)for i in range(10)]
    require(stages==history['hits'] and {str(i):n for i,n in enumerate(stages)if n}==
            totals['rows_by_round']==joins['hits'],'rounds')
    require(sum(stages)==totals['rows']==joins['rows']==361026 and
            sum(row['auto'] for row in groups)==totals['automatic']==101619,'totals')
    require(sum(row['selected'] for row in groups)==462645 and history['closed']==55,'leaf count')
    require(sum(row['rows'] for row in groups if row['i'] in [0,15,12,19,1,2,21,3])==87281,
            'last eight groups')
    require(totals['primary']==totals['n']==60445512758990871 and
            totals['denominator']==2**56,'exact rational')

def check_groups():
    lo,aux=ROOT/'Lower850',ROOT/'LowerReview'
    m=index()
    pins=manifest(aux/'MANIFEST.sha256',
                  '0ed88d40fa8c9de167e4a4db1ef311fe528e879c79514410ac9743281a1c1f0c',82)
    for k,h in pins.items():
        require(digest(aux/k)==h,k)
    receipts=aux/'receipts'
    for f,g in [('release.json','release.json'),('lower/joins.json','lower/joins.json'),
                ('lower/original.json','lower/original.json'),('SHA256SUMS.txt','history/inputs.sha256')]:
        require(digest(receipts/f)==m[g],g)
    totals=read(lo/'totals194.json')
    require(digest(receipts/totals['replay'])==m['history/'+totals['replay']],'historical receipt')
    edits=read(lo/'evidence/accepted66.json')
    old=read(receipts/'evidence/accepted66.json')
    require(edits['compiler']==m['evidence/compiler.json'] and
            old|dict(compiler=edits['compiler'])==edits,'historic compiler binding')
    joins=read(lo/'lower/joins.json')
    keys=[f'f{i:02d}.jsonl' for i in range(55)]
    require(joins['hashes']==[m['lower/patch/'+k] for k in keys] and
            edits['patches']==dict(zip(keys,joins['hashes'],strict=True)),'patch hashes')
    history=read(aux/'h9report33a.log')
    cross(history,totals,joins)
    controls=[
        (0,('groups',4,'i'),5,'indices'),(0,('groups',1,'pending',-1),1,'unfinished'),
        (1,('rows_by_group','4'),1,'per group'),(1,('n',),totals['n']+1,'exact rational'),
        (1,('denominator',),2**55,'exact rational'),(2,('hits','8'),7,'rounds'),
        (2,('rows',),361025,'totals')]
    for i,path,value,reason in controls:
        z=copy.deepcopy((history,totals,joins))
        node=z[i]
        for key in path[:-1]:node=node[key]
        require(node[path[-1]]!=value,'empty mutation')
        node[path[-1]]=value
        try:cross(*z)
        except ValueError as err:require(err.args==(reason,),('wrong reason',err))
        else:raise AssertionError(path)
    cross(history,totals,joins)
    print('GROUPS PASS',len(history['groups']),'groups,',sum(history['hits']),'rows,',
          len(controls),'rejected mutations')

def compare(a,b,count,bound):
    require(a['sha256']==b['sha256'] and a['rows']==b['rows']==count,'table or count')
    low,high=Fraction(a['lower']),Fraction(a['upper'])
    lo,hi=Fraction(b['lower']),Fraction(b['upper'])
    require(low <= lo <= hi <= high < bound,'area intervals')
    return hi-lo

def main():
    check_groups()
    main=read(ROOT/'Upper218/proof33.json')
    independent=json.loads((ROOT/'UpperReview/audit33b.log').read_bytes().splitlines()[-1])
    require(main['status']==independent['status']=='PASS' and
            independent['proof']==digest(ROOT/'Upper218/proof33.json'),'upper receipt')
    for name,count,cap in [('compact',746,'0.84407416471579134975'),('dense',30764,'0.84407416185983639547')]:
        b,=[x for x in independent['tables']if x['version']==218 and x['source']==name]
        width=compare(main[name],b,count,Fraction(cap))
        print('AREA INTERVAL PASS',name,count,'width',width)
    n,d=60445512758990871,2**56
    require(n*10**6-838850*d==275021886400,'integer margin')
    gap=Fraction('0.84407416185983639547')-Fraction(n,d)
    require(Fraction('0.83885000000381')<Fraction(n,d) and
            0<gap<Fraction('0.00522416185602'),'endpoint comparisons')
    print('ARCHIVE COMPARISON PASS, difference of the stated endpoints',gap)

if __name__=='__main__':main()
