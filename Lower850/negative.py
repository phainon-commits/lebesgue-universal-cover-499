"""Regression tests at the actual checker entry points, using isolated files."""
import json,sys,os,tempfile
from pathlib import Path
from fractions import Fraction
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root/'lower'))
ok=[]
def check(t):
    if not t:raise ValueError('unexpected control result')
def reject(name,fn):
    try:fn()
    except (ValueError,IndexError,KeyError,TypeError,OverflowError,AssertionError) as ex:
        ok.append([name,type(ex).__name__,str(ex)[:100]])
        return
    raise RuntimeError('accepted invalid case '+name)
def fresh_file(temp,name,data):
    src=temp/name
    check(src.resolve().parent==temp.resolve())
    if isinstance(data,(dict,list)):
        data=json.dumps(data).encode()
    with src.open('xb') as f:f.write(data)
    return src

def key_checks():
    from patch import patch_entry
    for k in (1,273395):
        valid=[k,['D']]
        check(patch_entry(json.dumps(valid).encode(),k)==valid)
    for name,item in [('boolean key',[True,['D']]),('float key',[1.0,['D']]),
                      ('string key',['1',['D']]),('null key',[None,['D']]),
                      ('wrong key',[2,['D']]),('too short',[1]),
                      ('too long',[1,['D'],0]),('wrong outer type',{'1':['D']})]:
        bad=json.dumps(item).encode()
        reject_key(name,lambda:patch_entry(bad,1))

def reject_key(name,fn):
    try:fn()
    except ValueError as exc:
        check(str(exc)=='invalid patch key')
        ok.append([name,type(exc).__name__,str(exc)])
        return
    raise RuntimeError('accepted invalid patch key '+name)

def live_key_check(bad,bd,k,tree,strong):
    check(type(k) is int and 0<k<1<<53)
    (bad/'f00.jsonl').write_bytes(json.dumps([float(k),tree]).encode()+b'\n')
    reject_key('full replay float alias',lambda:strong.run(bd,bad))

def lower(temp,base,patch,level):
    os.chdir(root/'lower')
    from blocks import pin,read_table
    from verify import partition
    from twin import ReplayTwin as StrongReplay,readweak,project,seal_twin as seal
    bad=fresh_file(temp,'faulty.h8c',b'H8CERT1\n')
    reject('wrong input digest',lambda:pin(bad))
    table=read_table()[1]
    with Path("dominio_838300.h8c").open("rb") as f:
        fragment=f.read(table[0][0])
    header=fresh_file(temp,'header.h8c',fragment+b"H8CFIN1\n")
    reject('header with missing body',lambda:read_table(header))
    tab=table.copy();tab[0]=tab[1]
    reject('overlapping roots',lambda:partition(tab))
    reject('unattained target',lambda:StrongReplay(1000000))
    bd=Path(base);p=Path(patch)
    r=StrongReplay(level)
    r.e.bind(r.table[0])
    k,b,g,box,buf=next(z for z in readweak(bd,0,level) if project(z[3],r.regions,0)<0)
    with (p/'f00.jsonl').open('rb') as f:j,t=json.loads(f.readline())
    check(k==j)
    r.sub(t,box,buf,0,k)
    for name,tree in [
        ('below threshold',['D']),('invalid seventh pose split',[14,['D'],['D']]),
        ('backlink',['L',0]),('seventh body out of range',['T',999,['D']]),
        ('multi without test',['B','00']),('multi empty',['T',4,['B','']]),
        ('multi invalid fan',['T',7,['B','0156']]),('multi wrong argument',['T',9,['B',0]]),
        ('nested choices',['T',8,['T',11,['B','01']]]),
        ('seventh leaf without test',['A','00']),
        ('empty witness',['W','']),('missing sibling',[0,['D']])]:
        reject(name,lambda:r.sub(tree,box,buf,0,k))
    bad=temp/'patch';bad.mkdir()
    for i in range(55):
        fresh_file(bad,'f%02d.jsonl'%i,json.dumps([k,['L',0]]).encode()+b'\n' if i==0 else b'')
    reject('tampered full replay',lambda:seal(bd,bad,level))
    key_checks()
    live_key_check(bad,bd,k,t,r)
def main():
    os.chdir(root)
    with tempfile.TemporaryDirectory(dir=root,prefix='negative-') as d:
        tp=Path(d).resolve()
        check(tp.parent==root)
        if len(sys.argv)>1:lower(tp,sys.argv[1],sys.argv[2],int(sys.argv[3]))
        os.chdir(root)
    print(json.dumps(dict(rejected=len(ok),details=ok),indent=2))
if __name__=='__main__':main()
