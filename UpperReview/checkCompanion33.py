"""Check the joint upper-bound receipts. --replay recomputes both independent checks.
Python 3.11+, standard library. All inputs are read-only.
"""
import sys,json,re,subprocess,os,argparse,stat
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path

HERE=Path(__file__).resolve().parent
PINS={
    "review33geom.py": "c650c606b53b85bea0efc0701de0e3f23883740f44a4a6801369db9b92579b1d",
    "review33r.py": "d832b01b5cb0b681744507e5c4fda588f3a028d697c94fac0d0b438389b9a569",
    "review33g.py": "3dc3030f63f40a1daa0c3654b8109424edc2134a7aa8e6d992fc9e4a3c224c8c",
    "inputs33b.json": "f6d202ee751a1e96d4995b01a12e332ef131ef53728228fafd512b0328a0243e",
    "reviewEndpoint33.py": "ab32b7caec58b17858debd406f39882e192323259905c7af373958ade5a2a3f1",
    "verifyIndependent33.py": "48dd15e89e9e901f7cb746a7df97b176ea679ba83de6e4f9f89012a2150dd522",
    "audit33b.log": "3f7ccc5ad9cc0b5df8c5e5602b81c41377f7d4afce14a90f96928190a330511a",
    "endpoint33a.log": "8bee4885359cfa0e3e8d6a0ca13c1cee80ceb83d9586da63fef879c32ccb6d6c",
    "parents33a.log": "e6029676d463a101cb5babbe126ca994f369c87bc7b7fea0e1af24a74b8acdbd",
    "pack218a.log": "eb0c480624c51f73178b3acfe9652e011992067015d196dfd18c5f01ecca3957",
    "build218a.log": "58df56f2123c6fc2e9b4960d57de8b4563a8329b18f1471d21426163b2a6c078"
}
PACKAGE='974ba53b47c6e28271a93d89c1d0882b48e90e088993ab336cc82ada099013e5'
PARENT='210be4746dcb38a028a50b600e0e74a6ba907e3a5a165ab7dc70fceec23f2a6c'
PROOF='b1145dbdf0c5f0058ada66d26dc0c466dc56e0ae25c11d3f83830dab40329b7a'
LIMIT='0.84407416185983639547'
PY=[sys.executable,'-B','-I','-S','-W','error','-X','utf8','-u']

def need(test,reason):
    if not test:raise ValueError(reason)

def stop():
    flag=os.getenv('RESEARCH_GUARD_STOP_FILE')
    if flag and Path(flag).exists():raise SystemExit(75)

def name(key):
    need(key and '\\' not in key and ':' not in key and all(s not in ('','.','..') for s in key.split('/')),'file name')
    return key

def raw(path,expected):
    data=path.read_bytes()
    need(sha256(data).hexdigest()==expected,('changed input',str(path)))
    return data

def table(data):
    result={}
    for line in data.decode('utf-8').splitlines():
        tag,key=line.split('  ',1)
        need(re.fullmatch('[0-9a-f]{64}',tag) and name(key) not in result,'manifest key')
        result[key]=tag
    return result

def inventory(folder):
    allfiles=set()
    for f in folder.rglob('*'):
        flag=getattr(f.lstat(),'st_file_attributes',0)
        need(not f.is_symlink() and not flag & stat.FILE_ATTRIBUTE_REPARSE_POINT,'symlink')
        if f.is_file():allfiles.add(f.relative_to(folder).as_posix())
        else:need(f.is_dir(),'file type')
    return allfiles

def verify(root):
    files=table(raw(root/'MANIFEST.sha256',PACKAGE))
    need(len(files)==175 and inventory(root)==set(files)|{'MANIFEST.sha256'},'package inventory')
    old=table(raw(root/'PARENT213.sha256',PARENT))
    need(len(old)==143 and all(files['README213.md' if key=='README.md' else key]==v
                               for key,v in old.items()),'version continuity')
    for f,digest in files.items():
        stop()
        raw(root/f,digest)
    return json.loads(raw(root/'proof33.json',PROOF))

def source(folder=HERE):
    return {f:raw(folder/f,d) for f,d in PINS.items()}

def reports(d):
    return (json.loads(d['endpoint33a.log'].splitlines()[-1]),
            json.loads(d['audit33b.log'].splitlines()[-1]))

def evidence(g,p,primary):
    need(g['status']==p['status']==primary['status']=='PASS','receipt status')
    need(primary['parent_sha256']==PARENT and p['proof']==PROOF and p['input']==PINS['inputs33b.json'],'proof identity')
    need(g['negative']==['.006594'] and len(g['critical20']['minima'])==11 and
         g['critical20']['rectangles']==256,'critical control')
    ys=[x for row in g['margins20'].values()for x in row]
    need(len(ys)==99 and min(ys+g['critical20']['minima'])>0,'angle margin')
    grid=g['grid']
    need(grid['closed']=={'paid':242,'third':362,'tilt':8} and
         set(grid['fraction'])==set(grid['closed'])==set(grid['margin30']) and
         grid['tried']==2*sum(grid['closed'].values())-1==1223,'covering tree')
    need(all(Q(s)>0 for s in grid['fraction'].values()) and
         sum(map(Q,grid['fraction'].values()))==1 and all(min(x)>0 for x in grid['margin30'].values()),'angle coverage')
    need(len(p['tables'])==3,'table count')
    last=Q(1)
    summary=[]
    for i,(v,m,c)in enumerate(((217,'compact',726),(218,'compact',746),(218,'dense',30764))):
        t=p['tables'][i]
        n=t['rows']
        lo,hi=Q(t['lower']),Q(t['upper'])
        need(0<lo<=hi<Q(t['strict'])<last and 10**80*(hi-lo)<=n,'area order')
        need((v,m,c)==(t['version'],t['source'],n) and n==sum(t['families'].values()),'table identity')
        need(set(t['controls'])==set(t['gaps'])|{'duplicate','reversal'}==set(t['families'])|{'duplicate','reversal'}
             and min(t['gaps'].values())>0,'outward support')
        if v==218:
            u=primary[m]
            need(all(u[key]==t[key]for key in ('rows','families','strict','sha256')),'two tables')
            need(Q(u['lower'])<=Q(u['third'][0])<=lo<=hi<=Q(u['third'][1])<=Q(u['upper']),'area containment')
            need(u['negative']==34 and u['price_negative']==9 and
                 u['pairs']==(n*n if m=='compact' else 0),'primary controls')
        last=lo
        summary.append([c,t['upper']])
    need(hi<Q(LIMIT),'upper limit')
    z=p['geometry']['right']
    need(z['ordinary']['checks']==3888 and z['low']['checks']==2240 and z['low']['bands']==40 and
         z['transfer']['cells']==1284 and z['transfer']['gap20']>0 and
         [o['cells']for o in z['small']]==[7,20] and all(o['gap20']>0 for o in z['small']),'right arc')
    a=p['geometry']['angles']
    need([len(a[x]) for x in ('base','extended','wide')]==[95,51,22]and
        a['weak']==['wide bound',199,'moving',933249,933946] and a['wide']['199'][1]>=933946,'left arc')
    return summary

def historical(d):
    lines=d['parents33a.log'].decode('utf8').splitlines()
    need(lines[0].split()[1]==lines[-1].split()[1]==PARENT and
         lines[-2]=='REPLAY PASS parents_recomputed=True regenerated=True','parent history')
    stages=['PARENTS PASS 7 reports, 85 negative controls','FIXED PASS 28 reference reports',
            'ADAPTIVE PASS [255, 240, 270]','COMPACT PASS [186, 187, 188]','DENSE PASS [186]']
    need(all(lines.count(k)==1 for k in stages),'parents')
    need(sum('canonical SHA256' in x for x in lines)==48,'canonical reports')
    for l,n in zip(lines[-4:-2],(700,30718),strict=True):
        t=json.loads(l)
        need(t['area']['rows']==n and t['rebuilt'] is True and t['status']=='PASS','parent tables')
    build=d['build218a.log'].decode('utf8').splitlines()
    pack=d['pack218a.log'].decode('utf8').splitlines()
    need(' BUILD PASS 218 ' in build[-1] and build[-1].split()[-1]==PROOF and
         ' PACK PASS ' in pack[-1] and pack[-1].split()[-1]==PACKAGE and
         pack[-2]=='CERTIFICATES PASS 218 746 30764 0.844074161859837' and
         'SECOND ANGULAR CHECK PASS 22 DIRECTIONS 88 BRANCHES 19 REJECTIONS' in pack,'primary history')

def replay(f,args,receipt):
    stop()
    cmd=PY+[str(HERE/f),*args]
    data=subprocess.run(cmd,cwd=HERE,stdout=subprocess.PIPE,check=True).stdout
    need(data.decode('utf8').splitlines()==receipt.decode('utf8').splitlines(),('different replay',f))
    print('MATCH',f,flush=True)
    return json.loads(data.splitlines()[-1])

def controls(g,p,main):
    from copy import deepcopy
    tests=[(0,('grid','fraction','paid'),'0','angle coverage'),
           (0,('grid','tried'),1221,'covering tree'),
           (0,('grid','margin30','third',0),0,'angle coverage'),
           (0,('negative',),[],'critical control'),
           (1,('tables',2,'upper'),'0.844074162','area order'),
           (1,('tables',1,'version'),217,'table identity'),
           (1,('tables',2,'gaps','extend214'),0,'outward support'),
           (1,('geometry','angles','weak',3),933946,'left arc'),
           (1,('geometry','right','transfer','gap20'),0,'right arc'),
           (2,('compact','pairs'),0,'primary controls'),
           (2,('dense','third',0),'1','area containment'),
           (2,('parent_sha256',),'0'*64,'proof identity')]
    for index,keys,new,reason in tests:
        row=deepcopy([g,p,main])
        t=row[index]
        for key in keys[:-1]:t=t[key]
        t[keys[-1]]=new
        try:evidence(*row)
        except ValueError as ex:need(ex.args[0]==reason,('wrong negative',reason,str(ex)))
        else:raise ValueError(('accepted negative',keys))
    return len(tests)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--package',type=Path)
    ap.add_argument('--replay',action='store_true')
    opt=ap.parse_args()
    need(sys.version_info>=(3,11) and sys.flags.isolated and sys.flags.no_site and
         sys.dont_write_bytecode,'Python environment')
    if opt.package:
        folder=opt.package.resolve(strict=True)
    else:
        target=HERE.parent/'Upper218'/'proof33.json'
        folder=target.parent
    inputs=source()
    primary=verify(folder)
    historical(inputs)
    g,p=reports(inputs)
    result=evidence(g,p,primary)
    count=controls(g,p,primary)
    print('INPUT PASS 175 143 12',flush=True)
    if opt.replay:
        g=replay('reviewEndpoint33.py',[],inputs['endpoint33a.log'])
        p=replay('verifyIndependent33.py',['--package',str(folder),'--proof-sha256',PROOF],
                 inputs['audit33b.log'])
        need(verify(folder)==primary and evidence(g,p,primary)==result and source()==inputs,'final consistency')
    print(json.dumps(dict(status='PASS',upper=LIMIT,matching_reports=2 if opt.replay else 0,
               alterations_rejected=count,tables=result),sort_keys=True))

if __name__=='__main__':main()
