"""Independent acceptance of 217 and 218.
Run from a sibling directory of the package or specify the package root.
Only data and literal tables are read from the package. No replay code is imported.
"""
from pathlib import Path
import sys,os,ast,collections,argparse,json
from hashlib import sha256
from fractions import Fraction as Q

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import review33geom as geo
import review33g as g
import review33r as rr
from review33geom import need,stop,top,Frame,K,S

INPUT='f6d202ee751a1e96d4995b01a12e332ef131ef53728228fafd512b0328a0243e'
PANEL='local42/major57/sol74/spin127/advance133/arc218.json'
TABLE_NAME='terra213/'
AREA=10**80
NEW={'top217','g216','g218','r216','extend214'}
SINGLES={'-u','+u','+w','-w','+v','tilt','E','C','Balance108','UeTe','top217'}

def fields(entries):
    d=dict(entries)
    need(len(d)==len(entries),'duplicate key')
    return d

def invalid(s):
    raise ValueError(('bad number',s))

def decode(raw):
    return json.loads(raw,object_pairs_hook=fields,parse_float=invalid,parse_constant=invalid)

def read(f,pin=None):
    need(f.is_file() and not f.is_symlink(),'not regular file')
    raw=f.read_bytes()
    if pin is not None:need(sha256(raw).hexdigest()==pin,('hash',str(f)))
    return raw

def const(raw,name):
    doc=ast.parse(raw)
    item,=[x.value for x in doc.body if isinstance(x,ast.Assign) and
           any(isinstance(t,ast.Name) and t.id==name for t in x.targets)]
    return ast.literal_eval(item)

def inputs(src,local):
    config=decode(read(HERE/'inputs33b.json',INPUT))
    mats={f:read((HERE if f.startswith('review33') else src)/f,h)
          for f,h in config['hashes'].items()}
    for mod in (geo,g,rr):
        path=Path(mod.__file__).resolve()
        need(path.parent==HERE and path.name in mats,'import path')
    record=decode(mats['contact214/proof218.json'])
    rev=decode(mats['contact214/reverse214.json'])
    xs=const(mats['contact214/extra214.py'],'ANCHORS')
    extra={int(i):z for i,z in config['extra'].items()}
    wide={int(i):v[0]for i,v in record['first_rows'].items()}
    pts=rr.Rknots(const(mats['terra213/cap216.py'],'DATA'))
    belt=const(mats['terra213/right213.py'],'BELT')
    panels=decode(read(local/PANEL,config['parent'][PANEL]))['prices']
    need(len(panels)==121,'inherited left panels')
    T=top()
    price,proof=g.all_points(T,rev,xs,extra,wide,218)
    previous={i:z for i,z,*_ in rev}
    for i,z in extra.items():
        previous[i]=max(previous.get(i,0),z)
    need(sorted(previous)==sorted(price)==list(range(66,201)),'prices')
    need(all(price[i]==(wide[i] if i>=179 else previous[i]) for i in price),'new prices')
    cert=dict(angles=proof,contraction=T['contraction'],tight={k:T[k].bounds(10**41)
              for k in ['b','c','d','sd','Bc']})
    return config,T,panels,pts,belt,previous,price,cert

def cross(a,b,c):
    x,y,z=a
    p,q,r=b
    h,k,t=c
    return (x*q-y*p)*t+(p*k-q*h)*z+(h*y-k*x)*r

def vertex(p,q):
    a,b,c=p
    u,v,w=q
    d=a*v-u*b
    need(d>0,'adjacent turn')
    X,Y=c*v-b*w,a*w-c*u
    need(abs(X)<d and abs(Y)<d,'bounded by unit square')
    return X,Y,d

def chain(vertices,seq):
    hull=[]
    for i in seq:
        while len(hull)>1 and cross(vertices[hull[-2]],vertices[hull[-1]],vertices[i])<=0:
            hull.pop()
        hull.append(i)
    return hull[:-1]

def perimeter(rows):
    """Each vertex must be an extreme point, in the order of the input.
    Triangulate using the off-center rational point (1/7,1/8).
    """
    planes=[line[0] for line in rows]
    n=len(planes)
    need(n>=3,'no polygon')
    vertices=[vertex(planes[i-1],planes[i]) for i in range(n)]
    order=sorted(range(n),key=lambda i:(Q(vertices[i][0],vertices[i][2]),
                                         Q(vertices[i][1],vertices[i][2])))
    h=chain(vertices,order)+chain(vertices,reversed(order))
    need(len(h)==n and all(h[j]==(h[0]+j)%n for j in range(n)),'extremity and order')
    interior=(8,7,56)
    lo=hi=0
    for i,(a,b,c) in enumerate(planes):
        if i%1024==0:stop()
        st,en=vertices[i],vertices[(i+1)%n]
        for x,y,t in (st,en):
            need(a*x+b*y==c*t,'incidence')
        need(8*a+7*b<56*c,'interior point')
        num=cross(interior,st,en)
        need(num>0,'triangulation')
        denom=112*st[2]*en[2]
        k,r=divmod(num*AREA,denom)
        lo+=k
        hi+=k+(r!=0)
    need(0<lo<=hi<AREA and hi-lo<=n,'outward error')
    return lo,hi

def fmt(x):
    return '0.'+str(x).zfill(80)

def key(row):
    return (tuple(row[0]),*row[1:])

def rejection(call,tag):
    try:
        call()
    except ValueError as ex:
        err=ex.args[0]
        message=err[0] if isinstance(err,tuple) else err
        need(message in tag,('unexpected rejection',message))
        return str(message)
    raise ValueError('negative accepted')

def read_old(local,mode,config):
    tag='poly58/'+mode+'186.json'
    rows=decode(read(local/tag,config['parent'][tag]))['lines']
    old={key(row) for row in rows if row[1] not in ('right','join')}
    need(len(old)==(215 if mode=='compact' else 14552),'old count')
    return old

def inspect(data,v,mode,old,packet,goal,entry=None,sample=False):
    cfg,T,panels,pts,_,previous,price,_=packet
    stem='joined' if mode=='compact' else 'dense'
    aft='audit' if mode=='compact' else 'auditDense'
    pin=(cfg['compact'] if v==218 else cfg['hashes']['terra213/joined217.json']) if mode=='compact' else entry['sha256']
    raw=read(data/(stem+str(v)+'.json'),pin)
    need(raw.endswith(b'\n'),'row terminator')
    doc=decode(raw)
    need(set(doc)=={'version','source','count','lines'} and type(doc['version'])is type(doc['count'])is int and
         (doc['version'],doc['source'])==(v,mode),'header')
    rows=doc['lines']
    n=doc['count']
    need(len(rows)==n and (n>20000 if mode=='dense' else n==(746 if v==218 else 726)),'row count')
    cert=decode(read(data/(aft+str(v)+'.json')))
    need((cert['status'],cert['version'],cert['mode'],cert['rows'])==('PASS',v,mode,n)
         and cert['digest_without_newline']==sha256(raw[:-1]).hexdigest(),'receipt')
    tally=dict(collections.Counter(t[1] for t in rows))
    need(tally==cert['families'] and all(tally[t]==1 for t in SINGLES) and tally['extend214']==119
         and ((v==218 and tally['g218']>0)or(v==217 and 'g218' not in tally)),'families')
    tilt,=[row[0] for row in rows if row[1]=='tilt']
    F=Frame(T,panels,pts,previous,tilt)
    J=Frame(T,panels,pts,price,tilt)
    vals={}
    controls={}
    observed=set()
    cases=list({x[1]:x for x in rows}.values()) if sample else rows
    for j,row in enumerate(cases):
        if j%256==0:stop()
        tag=row[1]
        A=J if tag=='g218' else F
        if tag=='g218':
            need(179*row[3]<=2000*row[2]<=200*row[3],'wide provenance')
        gap=A.check(row)
        k=key(row)
        need(k not in observed and (tag in NEW or k in old),'provenance')
        observed.add(k)
        vals[tag]=min(gap,vals.get(tag,gap))
        if tag not in controls:
            amt=(gap*K*(10**6 if tag=='extend214' else 1)+S-1)//S+3
            mut=[[*row[0][:2],row[0][2]-amt],*row[1:]]
            reason=rejection(lambda:A.check(mut),{'support','join offset'})
            controls[tag]=[amt,reason]
    if sample:return dict(mode='sample',n=len(cases),controls=controls)
    need(len(observed)==n and len(controls)==len(tally),'coverage')
    lo,hi=perimeter(rows)
    malformed=list(rows[:3])+[rows[2]]
    controls['duplicate']=rejection(lambda:perimeter(malformed),{'adjacent turn'})
    controls['reversal']=rejection(lambda:perimeter(rows[::-1]),{'adjacent turn'})
    need(Q(cert['lower'])<=Q(lo,AREA)<=Q(hi,AREA)<=Q(cert['upper'])<goal,'independent area')
    strictint=hi*10**15//AREA+1
    strict='0.'+str(strictint).zfill(15)
    need(Q(hi,AREA)<Q(strict)<=goal,'requested upper')
    if entry is not None:
        need(all(cert[k]==entry[k] for k in ('lower','upper','rows','families')) and
             entry['sha256']==pin and strict==entry['strict'],'joint receipt')
    return dict(version=v,source=mode,rows=n,sha256=pin,families=tally,gaps=vals,controls=controls,
                lower=fmt(lo),upper=fmt(hi),strict=strict)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--package',type=Path)
    p.add_argument('--sample',action='store_true')
    p.add_argument('--proof-sha256')
    a=p.parse_args()
    need(sys.version_info>=(3,11) and sys.flags.isolated and sys.flags.no_site and
         sys.dont_write_bytecode,'Python environment')
    if a.package is not None:
        src=local=(a.package/'Upper255').resolve(strict=True)
        latest=src/'terra213'
        path=a.package/'proof33.json'
    else:
        src=HERE
        local,=(HERE.parents[1]/'outputs').glob('Lebesgue-*700*30718*/Upper255')
        latest=HERE/'terra213/run33_218'
        path=latest/'proof33.json'
    packet=inputs(src,local)
    config,T,panels,pts,belt,previous,price,cert=packet
    old=read_old(local,'compact',config)
    t=inspect(src/'terra213',217,'compact',old,packet,Q('.844074228234801'),sample=a.sample)
    if a.sample:
        print('SAMPLE PASS',json.dumps(t,sort_keys=True))
        return
    print('217 compact PASS',t['rows'],t['strict'],flush=True)
    cert['right']=rr.verify(pts,belt)
    print('RIGHT PASS',cert['right']['transfer'],flush=True)
    need(a.proof_sha256 is not None,'proof hash required')
    proof=decode(read(path,a.proof_sha256))
    need(proof['version']==218 and proof['status']=='PASS' and
         proof['parent_sha256']=='210be4746dcb38a028a50b600e0e74a6ba907e3a5a165ab7dc70fceec23f2a6c','parent')
    results=[t]
    for mode in ('compact','dense'):
        stop()
        if mode=='dense':old=read_old(local,mode,config)
        item=inspect(latest,218,mode,old,packet,Q('.844074164715792'),proof[mode])
        need(Q(item['upper'])<Q(results[-1]['lower']),'strict improvement')
        print('218',mode,'PASS',item['rows'],item['strict'],flush=True)
        results.append(item)
    print(json.dumps(dict(status='PASS',tables=results,geometry=cert,proof=a.proof_sha256,
              input=INPUT),separators=(',',':'),sort_keys=True))

if __name__=='__main__':
    main()
