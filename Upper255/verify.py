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
        print('CERTIFICATE',json.dumps(dict(main=doc,independent=chk),sort_keys=True),flush=True)
    print(mode.upper(),'PASS',indexes)

if __name__=='__main__':
    need(len(sys.argv)==2 and sys.flags.isolated and sys.version_info>=(3,11),'usage or Python version')
    section=sys.argv[1]
    if section=='fixed':fixed()
    elif section=='adaptive':adaptive()
    elif section in ('compact','dense'):polygon(section)
    else:raise ValueError(section)
