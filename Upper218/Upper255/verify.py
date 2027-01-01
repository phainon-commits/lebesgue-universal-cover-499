"""Recheck fixed upper-bound certificates in clean Python processes."""
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import json, subprocess, sys

ROOT=Path(__file__).resolve().parent
R=ROOT/'uw28/right74/right90'
L=ROOT/'local42/major57/sol74/spin127/advance133'
P=ROOT/'poly58'
GOLD=json.loads((ROOT/'checks.json').read_bytes())
CASES={
    255:(186,'entry215 carry216 ceiling217b arc218',600809),
    240:(187,'entry211b carry212 ceiling213b arc214',581871),
    270:(188,'entry219b carry220b ceiling221b arc222',619075),
}
seen=set()

def need(t,why):
    if not t:raise ValueError(why)

def digest(x):
    return sha256(json.dumps(x,sort_keys=True,ensure_ascii=True,separators=(',',':'),
                             allow_nan=False).encode('ascii')).hexdigest()

def call(folder,name,*args,expected=True):
    cmd=[sys.executable,'-B','-I','-S','-W','error','-X','utf8',str(folder/(name+'.py'))]
    print('check',name,*[Path(str(a)).name for a in args],flush=True)
    b=subprocess.check_output(cmd+list(map(str,args)),cwd=folder)
    x=json.loads(b)
    if expected:
        need(name not in seen and digest(x)==GOLD[name],(name,'reference output',digest(x)))
        seen.add(name)
    if name.startswith('arc'):
        need(b.replace(b'\r\n',b'\n')==(folder/(name+'.json')).read_bytes(),(name,'arc bytes'))
    rejects=next((len(x[k]) for k in ('reject','rejected','controls','negative') if k in x),0)
    if 'arc' in x:rejects+=len(x['arc']['rejected'])
    print('ok',name,'canonical SHA256',digest(x),'top-level controls + real arc',rejects,flush=True)
    return x

def fixed():
    sm=call(R,'adjust_smoke')
    need(sm['status']=='SCALAR' and len(sm['cases'])==11 and
         sum(len(a['negative']) for a in sm['cases'])==33,'scalar test')
    sv=call(R,'seven_cut')
    need(sv['tables'] is False and len(sv['fixed'])==11 and len(sv['controls'])==10,'witness')
    tg=call(R,'tangent185')
    need(tg['status']=='PASS' and tg['tests']==44 and len(tg['rejected'])==20 and
         min(a for c in tg['results'] for a in c['margin'])>0,'small')
    od=call(R,'ord_end')
    need(od['status']=='ORDINARY' and sum(x['coefficients'] for x in od['cases'])==11088
         and all(len(x['groups'])==6 and len(x['refused'])==2 for x in od['cases']),'ordinary')
    tr=call(L,'transfer223')
    need(tr['status']=='PASS' and len(tr['negative'])==7 and len(tr['lower'])==9 and
         all(len(t)==7 and min(t)>0 for t in tr['lower'].values()),'transfer')
    print('small 44 supports / ordinary 11088 coefficients / transfer 63 quadratic tests')
    for n,(idx,scripts,peak) in CASES.items():
        for key in scripts.split():
            z=call(L,key)
            need(z['status']=='PASS' and list(map(Q,z['step']))==[Q(n,10**6)]*2,key)
        need(len(z['prices'])==121 and z['denominator']==10**8,'121 arc panels')
        for stem in ['belt','joint']:
            out=call(R,stem+str(n))
            need(out['status']=='PASS' and Q(out['step'])==Q(n,10**6),stem)
        result=call(R,'case'+str(n),L/(key+'.json'))
        y=result['arc']
        need(result['status']=='PASS' and y['panels']==121 and y['peak']==peak and
             len(y['rejected'])==4,'left / right')
        print('step',n,'compact',idx,'121 panels, peak',peak)
    need(call(L,'left255v')['status']=='PASS','parameter bridge')
    tests=call(P,'seven189')['necessary']
    need([(t['step'],t['applicable'],t['conflicts']) for t in tests]==
         [(255,277,0),(240,277,0),(270,278,0)],'seven-point regression')
    need(seen==set(GOLD)-{'table186','table187','table188'},'incomplete fixed ledger')
    print('FIXED PASS',len(seen),'reference reports')

def parents():
    book=json.loads((ROOT/'parents.json').read_bytes())
    runs={}
    for folder,key,count,neg in [(P,'origin191',187,5),(L,'exact171',17,8),
            (L,'chord171',126,8),(L,'switch171b',55,17),(R,'chord_last',19,9),
            (P,'cone158',76,15),(P,'turn159',147,23)]:
        t=call(folder,key,expected=False)
        need(t['status']=='PASS' and len(t['rejected'])==neg and
             digest(t)==book[key],'report '+key)
        if folder==L:
            need(t==json.loads((folder/(key+'.json')).read_bytes()),'saved report')
            need(t['fields']==count,'fields')
        elif key=='origin191':
            need(t['endpoint_count']==len(t['endpoints'])==count,'endpoint count')
        else:
            need(len(t['checks'])==count,'checks')
        runs[key]=t
    need(set(book)==set(runs),'parent coverage')
    o,x,i,w,l,c,r=(runs[k] for k in
            'origin191 exact171 chord171 switch171b chord_last cone158 turn159'.split())
    def pair(x):
        a,b=map(Q,x)
        need(a<=b,'interval')
        return a,b
    def contains(big,small):
        a,b=pair(big)
        c,d=pair(small)
        return a<=c<=d<=b
    def gt(x,y):return pair(x)[0]>Q(y)
    def lt(x,y):return pair(x)[1]<Q(y)
    need(o['scale']==10**37 and o['cells']==64 and len(o['actions'])==12 and
         o['signs']['patterns']==729 and gt(o['projection'],'.00654915') and
         gt(o['endpoints']['dual val(R)'],'.0000248') and
         gt(o['chord_length'],'.04131') and lt(o['chord_length'],'.04132') and
         min(o['minima'].values())>0 and
         all(10**6*b<o['scale'] and 10**5*d<o['scale'] for b,d in o['contraction']),
         'origin')
    a,b0,c0,old,span,delta=o['inputs']
    F=x['full']['values']
    need(all(contains(t,a) for t in (w['a'],i['a'],l['checks']['a'])) and
         contains(a,[x['a']]*2) and
         all(contains(t,F['E']) for t in (i['inset'],w['inset'],span)) and
         contains(w['H'],F['H']) and contains(w['short_half'],F['z']) and
         contains(w['gamma_half'],F['gt']) and contains(i['half_tangent'],F['gt']),
         'reflection parameters')
    need(all(lt(F['row '+str(j)],'1e-5') and lt(F['offset '+str(j)],'1e-25')
             for j in range(3)) and w['cells']==36,'root proof')
    need(gt(i['full']['values']['projection'],'.0064202209') and
         gt(i['full']['values']['half_turn'],'.0003009'),'return angle')
    need(contains(['.000279','.0004'],F['E']) and lt(l['checks']['chord_y'],'-.00992')
         and all(gt(l['checks'][k],v) for k,v in {
        's0':'.109','F_slope':'.123','chord_x':'.00044','left_cone':'.00036',
        'right_cone':'.00453','T_tangent':'.0165','outside':'.00010','U_rate':'.942',
        'U_min':'.00370665','T_min':'.00801364'}.items()),'chord')
    need(pair(c['root'])==pair(r['depth']) and pair(r['slope'])==(Q('.005746'),)*2
         and all(gt(c['checks'][k],v) for k,v in
                 {'left sign':'1.66e-31','right sign':'9.44e-29','speed':'.945'}.items())
         and all(gt(r['checks'][k],v) for k,v in
                 {'low endpoint':'1.51e-9','low tilt':'1.12e-9','C short':'.00003213',
                  'terminal F':'.00000159','terminal b lower':'.09494',
                  'terminal tilt combined':'.55327'}.items()),'extra support')
    sys.path.insert(0,str(ROOT))
    import supports as dual
    _,result=dual.solve()
    def box(x):return [Q(t,dual.S) for t in x]
    need(dual.A==Q(x['a']) and dual.E0==Q(x['center'][0]) and
         pair(x['radius'])==(Q('1e-23'),)*2 and dual.DLO==pair(c['root'])[0] and
         all(contains(ref,box(got)) for ref,got in
             zip([b0,c0,*o['n']],result['bounds']+result['normal'],strict=True)),
         'independent top and support inputs')
    print('PROOF_INPUTS',json.dumps(dict(b=b0,c=c0,phase=delta,depth=r['depth'],
            E=F['E'],projection=o['projection'],top=result,scale=dual.S),sort_keys=True))
    print('PARENTS PASS',len(runs),'reports,',sum(len(t['rejected']) for t in runs.values()),
          'negative controls')

def adaptive():
    for n,(idx,_,_) in CASES.items():
        x=call(R,'adjust',n,expected=False)
        need(x['status']=='PASS' and Q(x['step'])==Q(n,10**6),'profile')
        sys.path.insert(0,str(P))
        from importlib import import_module
        prices=import_module('joint%d'%idx).PRICE
        need([(Q(h),Q(k)) for h,k in x['pieces']]==[(Q(h,10**6),Q(k,10**6))
             for h,k in prices],'table mismatch')
        for k in ('small','ordinary','transfer'):
            y=x['checks'][k]
            need(y['status']=='PASS' and y['pieces']==x['pieces'],('angle check',n,k))
            print(n,k,{a:v for a,v in y.items() if a in
                        ('tested','accepted','excluded','max_depth','gap','C_fallback','original_fallback')})
    print('ADAPTIVE PASS',list(CASES))

def polygon(mode):
    indexes=[186] if mode=='dense' else [v[0] for v in CASES.values()]
    for i in indexes:
        dense=mode=='dense'
        name=mode+str(i)+'.json'
        args=[mode]
        if dense and not (P/name).exists():args.append('--emit')
        doc=call(P,'table%d'%i,*args,expected=not dense)
        need(doc['regenerated'] is True and doc['status']=='PASS' and doc['file']==name,'proof')
        need(doc['count']>40000 if dense else doc['count']==499 and len(doc['rejected'])==33,'count')
        chk=call(ROOT,'direct',name,expected=False)
        need(chk['status']=='PASS' and chk['sha256']==doc['sha256'] and chk['count']==doc['count']
             and Q(chk['lo'],chk['unit'])<=Q(doc['upper'],doc['scale'])<Q(doc['limit'])
             and Q(doc['lower'],doc['scale'])<=Q(chk['hi'],chk['unit'])<Q(doc['limit']),'independent area')
        if i==186:
            count=41249 if dense else 499
            goal=Q('.844075308908675') if dense else Q('.844075312349875')
            pin=('6c9c489af4c8e6884d4c635d271afd6625f748fa4a476c4d1fe21529a5379f34' if dense else
                 'cf6b4fb85c52d9182480982c4067defe603c1f5f6501790b3da1a667e68f21f2')
            a=call(ROOT,'supports',name,expected=False)
            need(a['status']=='PASS' and len(a['rejected'])==24 and
                 a['count']==chk['count']==count and a['minimum']>0 and
                 pin==chk['sha256']==a['sha256'] and a['families']==doc['labels'],'all supports')
            bounds=[(chk['lo'],chk['hi'],chk['unit']),
                    (doc['lower'],doc['upper'],doc['scale']),
                    (*doc['determinant'],doc['unit'])]
            need(max(Q(t,d) for t,_,d in bounds)<=min(Q(u,d) for _,u,d in bounds)
                 and max(Q(u,d) for _,u,d in bounds)<goal,'joint strict area')
            print('SUPPORTS',json.dumps(a,sort_keys=True),flush=True)
        print('CERTIFICATE',json.dumps(dict(main=doc,independent=chk),sort_keys=True),flush=True)
    print(mode.upper(),'PASS',indexes)

if __name__=='__main__':
    need(len(sys.argv)==2 and sys.flags.isolated and sys.version_info>=(3,11),'usage or Python version')
    section=sys.argv[1]
    if section=='parents':parents()
    elif section=='fixed':fixed()
    elif section=='adaptive':adaptive()
    elif section in ('compact','dense'):polygon(section)
    else:raise ValueError(section)
