"""Compare the printed Lean coordinates to a local 838850 b-edition.

For the source-only edition give --header-only with lower_header.txt next to
this script. No writes, binary compilation or proof stream decompression.
Only the H8C
directory is read. Uses the package's point definitions after checking both
source hashes, then decodes the Lean lists and computes all independent
integer pair distances. The Lean kernel proofs do not invoke this script.
"""
from datetime import datetime,timezone
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from pathlib import Path
import argparse,io,json,re,struct,sys

HERE=Path(__file__).resolve().parent
HDIR='d3dc70c2ffaa877cb6d34c4e510e8b8f551c7479d7146b554c085defe3e20ee9'
MANIFEST='6272fd66a04a7a65626047742e77b5cc9dd26a4122803c520fe554933d704c03'
CERT='f2070928b27abbf47914b42616c95200bd1b72deb307df1422796c2ed982ee37'
CODES={'blocks.py':'17ebfc7f6b9e20451d0fe885e7ce8762cd3c68fdbf2d3134987668e323e6d37c',
       'bodies.py':'628b92c9909791949b00fe76f6fbd2ab388ab406c18ca388130d16be0a8fd50f'}
N,D,S,R=60445512758990871,2**56,83885000000381,48245311549456384
Q=2**55


def now():
    return datetime.now(timezone.utc).isoformat(timespec='milliseconds')


def need(ok,why):
    if not ok:raise ValueError(why)


def digest(raw):return sha256(raw).hexdigest()


PREFIX='f088f0734be3b3ec123d8b0251e35907cb0bdf1eab202ee79bbf798f868bd40c'
HISTORY='5f463fa91fdc5070b45ea4fcac4c71e15679e4ef000ae1d619651cf2a58d2a76'
CHANGED={'README.md','guard66.py','evidence/accepted66.json','evidence/compiler.json'}
PAYLOAD={'lower/dominio_838300.h8c'}|{f'lower/patch/f{i:02d}.jsonl' for i in range(55)}
STAGES=('cutoff_exact.py cutoff29.py lower_all.py review_engine.py review_extra.py '
        'frontier_check_test.py frontier_twin_test.py audit.py audit.json review_multi.py '
        'direct_test.py twin.py edge.py edge_negative.py preflight27.py preflight27.py '
        'frontier_twin.py direct.py negative.py').split()


def strict(raw):
    def unique(pairs):
        a=dict(pairs)
        need(len(a)==len(pairs),'repeated JSON field')
        return a
    def reject(token):raise ValueError('nonfinite value '+token)
    return json.loads(raw,object_pairs_hook=unique,parse_constant=reject)


def parse(raw):
    lines=raw.decode('utf8').splitlines()
    out={}
    need(len(lines)==124,'manifest count')
    for x in lines:
        tag,sep,name=x.partition('  ')
        need(sep and re.fullmatch('[0-9a-f]{64}',tag) and name and name not in out,'manifest row')
        out[name]=tag
    return out


def compare_editions(oldraw,newraw):
    need(digest(oldraw)==MANIFEST,'unknown input edition')
    old,new=parse(oldraw),parse(newraw)
    need(old.keys()==new.keys() and CHANGED|PAYLOAD<=set(new),'different input inventory')
    changed={name for name in new if new[name]!=old[name]}
    need(changed==(set()if oldraw==newraw else CHANGED),'unexpected edition change')
    need(new['lower/dominio_838300.h8c']==CERT,'H8C manifest link')
    return new,changed


def receipt_kind(rec,origin,current,in_history):
    need(rec['manifest_sha256']==origin and rec['continuation']==dict(enabled=False,stages=[],raw_blocks=0)
         and [s['name']for s in rec['steps']]==STAGES and rec['compiler']['checked_arithmetic']is True,
         'receipt provenance')
    if in_history:
        need(current!=MANIFEST and origin==MANIFEST,'historical Windows receipt expected')
    else:
        need(origin==current,'different live input manifest')
    suf='dll'if origin==MANIFEST else 'so'
    tools=rec['compiler']['binaries']
    need(set(tools)=={k+'.'+suf for k in ('engine','extra','multi','second')} and
         all(re.fullmatch('[a-f0-9]{64}',v) for v in tools.values()),'wrong compiler inventory')
    audit,main,test,walk,direct=(rec['steps'][i]['result']for i in (8,11,15,16,17))
    need(audit['unresolved']==0 and audit['cert']==main['domain']==CERT
         and audit['counts']==direct['counts']==[8488743,13906,365,8474527,32640918]
         and main['verified_numerator']==walk['verified_numerator']==direct['numerator']==N
         and main['target']==walk['target']==838850 and main['additional']==direct['extra']==361026
         and test['patch_files']==55 and direct['library']==tools['second.'+suf]
         and direct['full']is True and direct['sample']is None and walk['numerical_replay']is True,
         'incomplete arithmetic evidence')
    return 'historical-windows' if in_history else ('original-windows'if origin==MANIFEST else 'linux')


def check_files(folder,checked):
    raw=(folder/'SHA256SUMS.txt').read_bytes()
    sig=digest(raw)
    hpath=folder/'history'
    prev=raw if sig==MANIFEST else (hpath/'inputs.sha256').read_bytes()
    inputs,changed=compare_editions(prev,raw)
    small=sorted(set(inputs)-PAYLOAD)
    for key in small:
        data=(folder/key).read_bytes()
        need(digest(data)==inputs[key],('different local file',key))
    need(checked.parent in (folder,hpath) and re.fullmatch(r'checked-[0-9]{8}T[0-9]{12}Z\.json',checked.name),
         'select the current or archived receipt in the given edition')
    historic=checked.parent==hpath
    receipt=checked.read_bytes()
    if historic or sig==MANIFEST:need(digest(receipt)==HISTORY,'historical receipt hash')
    doc=strict(receipt)
    kind=receipt_kind(doc,MANIFEST if historic else sig,sig,historic)
    return doc,dict(kind=kind,manifest=sig,receipt=digest(receipt),unchanged=124-len(changed),
                    changed=sorted(changed),small_files_checked=len(small),payload_hashes_recomputed=0)


def decode(p,header_only):
    if header_only:
        raw=bytes.fromhex((HERE/'lower_header.txt').read_text('ascii'))
    else:
        with p.open('rb')as stream:raw=stream.read(5655)
    need(len(raw)==5655 and digest(raw)==PREFIX,'unexpected H8C header and directory')
    with io.BytesIO(raw) as f:
        need(f.read(8)==b'H8CERT1\n','directory magic')
        n=struct.unpack('<I',f.read(4))[0]
        need(1<n<=5000,'metadata length')
        meta=json.loads(f.read(n))
        need((meta['format'],meta['roots'],meta['blocks'],meta['rho1'],meta['ext1'])==
             ('H8C-1',12,55,72050,128),'directory layout')
        fam=meta['bodies']
        need(len(fam)==20 and [(s['fam'],s['n'])for s in fam[:2]]==[('R',9),('R',11)]
             and all(s['fam']in('P','H')for s in fam[2:]),'trial numbering')
        raw=f.read(55*76)
        need(digest(raw)==HDIR,'directory digest')
        end=f.tell()
    table=[]
    for i in range(55):
        x=memoryview(raw)[76*i:76*i+76]
        a,b=struct.unpack('<HH',x[:4])
        need(0<=a<20 and 0<=b<20 and a!=b,'trial index')
        axes=[]
        for l,r,d,k in struct.iter_unpack('<bbBI',x[4:60]):
            need(l<r and d<=8 and k<1<<d,'valid H8C axis')
            lo,hi=F(l,32),F(r,32)
            for shift in reversed(range(d)):
                if k>>shift&1:lo=(lo+hi)/2
                else:hi=(lo+hi)/2
            axes.append((lo*8192,hi*8192))
        table.append((a+4,b+4,tuple(axes)))
    return table,end,fam


def printed(text,expected):
    body=text.split('def rows : List Row := [',1)[1].split(']\n\ntheorem rows_length',1)[0]
    chunks=body.strip()[1:-1].split('⟩,\n  ⟨')
    need(len(chunks)==55,'printed row count')
    for i,(q,(a,b,want)) in enumerate(zip(chunks,expected,strict=True)):
        left,right,axes=q.split(', ',2)
        need((int(left),int(right))==(a,b),'different slots')
        found=tuple((int(x),int(y))for x,y in re.findall(r'\((-?\d+), (-?\d+)\)',axes))
        if i<12:
            need('fun _ => ' in axes and len(found)==3,'constant tail')
            found=(*found[:2],*found[2:]*6)
        else:need('six 'in axes,'six separate axes')
        need(found==want,('different dyadic endpoints',i))
    need(HDIR in text,'directory identifier')


def cover(rows):
    for _,_,axes in rows:
        need(axes[2:]==((0,8192),)*6,'root tail')
    cuts=sorted({x for _,_,axes in rows for a in axes[:2]for x in a}|{-128,8320})
    grid=cuts+[(l+r)/2 for l,r in zip(cuts,cuts[1:])]
    for u,v in product(grid,repeat=2):
        def matches(pair):
            x,y=pair
            return x[0]<=u<=x[1] and y[0]<=v<=y[1]
        need(any(matches(t[:2])for _,_,t in rows),'gap in closed rectangle')
    return len(grid)**2


def numbers(note,receipt):
    need(note==dict(certificate_sha256=CERT,denominator=D,guard=839083,
                    lower=838850,numerator=N,rows=361026),'release')
    need(len(receipt['steps'])==19
         and receipt['denominator']==D and receipt['strict_1e14']==S and all(
             type(receipt[k])is int and receipt[k]==N for k in (
                 'verified_numerator','primary_numerator','direct_numerator')),'old result')
    need(divmod(N*10**14,D)==(S,R) and (N*10**14-1)//D==S and
         F(838850,10**6)<F(S,10**14)<F(N,D)<F(8390831,10**7),'integer result')


def read_samples(text,i):
    prefix=f'def samples{i:02d} : List Sample := ['
    need(text.count(prefix)==1,'sample definition')
    raw=text.split(prefix)[1].split(']')[0]
    need(re.fullmatch(r'\s*\(\d+, \d+\)(?:,\s*\(\d+, \d+\))*\s*',raw),'natural half table')
    pts=[(int(x),int(y)-Q)for x,y in re.findall(r'\((\d+), (\d+)\)',raw)]
    need(len(pts)>=3 and pts[0][0]==pts[-1][0]==0,'mirror endpoints')
    return pts


def diameter(half):
    vals=half+[(-x,y)for x,y in half[-2:0:-1]]
    need(all(x>=0 for x,_ in half),'half orientation')
    full=max((x-X)**2+(y-Y)**2 for i,(x,y)in enumerate(vals)for X,Y in vals[:i])
    worst=max((x+X)**2+(y-Y)**2 for i,(x,y)in enumerate(half)for X,Y in half[:i+1])
    need(full==worst and full<=Q**2,'diameter or mirror reduction')
    return vals,Q**2-worst


def compare(text,i,full):
    half=read_samples(text,i)
    need(half==full[:len(half)],'different first half')
    pts,margin=diameter(half)
    coded=digest(json.dumps(pts,separators=(',',':')).encode())
    need(pts==full and coded in text,'ordered sample mismatch')
    return dict(slot=i,points=len(pts),half=len(half),point_hash=coded,margin=margin,
                unordered=len(pts)*(len(pts)-1)//2,triangle=len(half)*(len(half)+1)//2)


def bodies_from(b,fam,header_only):
    need(sys.dont_write_bytecode and sys.flags.isolated and sys.flags.no_site,
         'fresh interpreter with -B -I -S')
    for fn,h in CODES.items():
        need(digest((b/fn).read_bytes())==h,'wrong point formula')
    need('bodies'not in sys.modules and 'blocks'not in sys.modules,'imports already loaded')
    sys.path.insert(0,str(b))
    import bodies
    need(Path(bodies.__file__).resolve()==b/'bodies.py' and bodies.Q==Q,'wrong generator')
    if header_only:
        rows=[None]*6
        for spec in fam[2:]:
            p=bodies.five(spec['c']) if spec['fam']=='P' else bodies.odd(spec['n'],spec['ang'])
            bodies.irregular_check(p)
            bodies.validate(p,460)
            rows.append((p,None,spec))
        return rows
    from contextlib import chdir
    with chdir(b):
        points=bodies.bodies()
    need(bodies.Q==Q and len(points)==24 and sum(len(p) for p,_,_ in points)==11200,
         'trial catalogue')
    return points


def selector(text):
    expected='\n'.join(f'  | {i if i<17 else "_"} => ⟨expand samples{i+6:02d}, checked{i+6:02d}⟩'
                       for i in range(18))
    need(expected in text,'cloud order')


def main():
    start=now()
    p=argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    p.add_argument('--package',type=Path,required=True)
    p.add_argument('--checked',type=Path,required=True)
    p.add_argument('--header-only',action='store_true',help='read the pinned 5655-byte directory extract')
    opt=p.parse_args()
    data={path.stem:path.read_text(encoding='utf8') for path in sorted(HERE.glob('Lower*.lean'))}
    receipt,edition=check_files(opt.package.resolve(),opt.checked.resolve())
    note=strict((opt.package/'release.json').read_bytes())
    numbers(note,receipt)
    table,seek,fam=decode(opt.package/'lower/dominio_838300.h8c',opt.header_only)
    roots=data['LowerRoots']
    printed(roots,table)
    grid=cover(table[:12])
    selector(data['LowerEvidence'])
    points=bodies_from((opt.package/'lower').resolve(),fam,opt.header_only)
    results=[]
    for i in range(6,24):
        xs,_,spec=points[i]
        need(spec==fam[i-4],'different cloud definition')
        results.append(compare(data[f'LowerGrid{i:02d}'],i,xs))
    negatives=[]
    def reject(name,fn):
        try:fn()
        except (ValueError,IndexError):negatives.append(name);return
        raise AssertionError('accepted '+name)
    current=(opt.package/'SHA256SUMS.txt').read_bytes()
    historical=current if digest(current)==MANIFEST else (opt.package/'history/inputs.sha256').read_bytes()
    alt=parse(historical)
    for key in CHANGED:alt[key]=digest((key+' test input').encode())
    def encode(inputs):
        return ''.join(v+'  '+k+'\n' for k,v in inputs.items()).encode()
    fake=encode(alt)
    need(compare_editions(historical,fake)[1]==CHANGED,'four-entry compatibility')
    reject('manifest count',lambda:compare_editions(historical,fake.split(b'\n',1)[1]))
    reject('wrong baseline',lambda:compare_editions(fake,historical))
    reject('changed C source',lambda:compare_editions(historical,
           encode({**alt,'lower/engine.c':'0'*64})))
    reject('changed proof data',lambda:compare_editions(historical,
           encode({**alt,'lower/patch/f33.jsonl':'0'*64})))
    reject('missing guard update',lambda:compare_editions(historical,
           encode({**alt,'guard66.py':parse(historical)['guard66.py']})))
    simulated=dict(receipt,manifest_sha256=digest(fake),compiler=dict(receipt['compiler'],
        binaries={k.replace('.dll','.so'):v for k,v in receipt['compiler']['binaries'].items()}))
    need(receipt_kind(simulated,digest(fake),digest(fake),False)=='linux','Linux fixture')
    reject('wrong archive path',lambda:receipt_kind(simulated,digest(fake),digest(fake),True))
    reject('historical manifest for Linux',lambda:receipt_kind(simulated,MANIFEST,digest(fake),False))
    reject('partial Linux result',lambda:receipt_kind(dict(simulated,steps=receipt['steps'][:-1]),
           digest(fake),digest(fake),False))
    for i in range(12):
        reject('omit root '+str(i),lambda:cover(table[:i]+table[i+1:12]))
    reject('changed cap',lambda:numbers(dict(note,numerator=N-1),receipt))
    reject('different second threshold',lambda:numbers(note,dict(receipt,direct_numerator=N+1)))
    reject('next decimal',lambda:numbers(note,dict(receipt,strict_1e14=S+1)))
    reject('wrong pair',lambda:printed(roots.replace('⟨4, 5,','⟨5, 4,',1),table))
    reject('wrong side',lambda:printed(roots.replace('(-128, 0)','(-129, 0)',1),table))
    reject('missing nonroot',lambda:printed(roots[:roots.rindex('⟩,\n  ⟨')],table))
    reject('wrong slot',lambda:selector(data['LowerEvidence'].replace('samples06','samples07')))
    reject('mirror diameter',lambda:diameter([(0,0),(Q//2+1,0),(0,1)]))
    reject('vertical gap',lambda:diameter([(0,0),(1,0),(0,Q+1)]))
    reject('bad half',lambda:diameter([(0,0),(-Q//2,0),(0,1)]))
    for i in range(6,24):
        reject('wrong list '+str(i),lambda:compare(data[f'LowerGrid{i:02d}'],i,points[i][0][::-1]))
    sums={k:sum(r[k]for r in results)for k in ('points','half','unordered','triangle')}
    print(json.dumps(dict(start=start,finished=now(),scope='metadata and independent integer checks only, Linux routing includes a synthetic unit test',
          tool=digest(Path(__file__).read_bytes()),sources=CODES,
          lean={name:digest((HERE/(name+'.lean')).read_bytes())for name in data},
          edition=edition,original_manifest=MANIFEST,directory_read=seek,
          directory_source='hex-extract' if opt.header_only else 'package',
          table_sha256=HDIR,groups=55,axes=440,slots=110,grid=grid,denominator=D,numerator=N,
          floor_1e14=S,remainder=R,aggregate=sums,clouds=results,negative=negatives),
          sort_keys=True,indent=2))


if __name__=='__main__':main()
