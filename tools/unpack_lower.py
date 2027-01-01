"""Extract the pinned ZIP into a fresh directory after checking it against this tree."""
from pathlib import Path
from zipfile import ZipFile
import hashlib,re,sys

TREE=Path(__file__).resolve().parents[1]/'Lower850'
ASSET='lebesgue-lower-0838850.zip'
SHA256='4f71faa3c640eafa175a6cf0f21239d9da76b8f8524fb5fdc5bab9c4459ab727'
INPUTS='26a98f2063adedc4e77a39aab3ca53795408a6d1301d25e5197643d177091708'
RECEIPTS='da0616575319aef2cb96cc41820efea110c9c0026ed6bf6deb24ccd71de154bb'
STREAMS={'lower/dominio_838300.h8c'}|{f'lower/patch/f{i:02d}.jsonl' for i in range(55)}

def require(flag,what):
    if not flag: raise ValueError(what)

def digest(file):
    with file.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()

def manifest(file,sha,n):
    require(digest(file)==sha,file)
    data=file.read_text('utf8').splitlines()
    files={}
    for line in data:
        h,k=line.split('  ',1)
        require(re.fullmatch('[a-f0-9]{64}',h) and '\\' not in k and
                k not in files and not Path(k).is_absolute() and
                Path(k).as_posix()==k and '..' not in Path(k).parts,k)
        files[k]=h
    require(len(files)==n,file)
    return files

def index():
    first=manifest(TREE/'SHA256SUMS.txt',INPUTS,124)
    second=manifest(TREE/'RECEIPTS.sha256',RECEIPTS,18)
    require(not first.keys()&second.keys() and STREAMS<=first.keys(),'overlap or missing file')
    files={**first,**second,'RECEIPTS.sha256':RECEIPTS}
    present={p.relative_to(TREE).as_posix() for p in TREE.rglob('*') if p.is_file()}
    require(len(files)==143 and present==files.keys()-STREAMS,'tree inventory')
    for k in present:require(not (TREE/k).is_symlink() and digest(TREE/k)==files[k],k)
    return files

def inventory(names,files):
    require(len(names)==len(files) and set(names)==set(files),'ZIP inventory')

def self_test():
    files=index()
    ok=list(files)
    inventory(ok,files)
    for bad in [ok[:-1],ok+[ok[0]],['../bad']+ok[1:],ok[1:]+[ok[1]]]:
        try:inventory(bad,files)
        except ValueError:continue
        raise AssertionError('bad inventory accepted')
    print('LOWER INDEX PASS 87 tracked files, 56 streams, 4 rejected inventories')

def unpack(path,dest):
    files=index()
    require(path.stat().st_size==955339450 and digest(path)==SHA256,'ZIP size or SHA-256')
    dest.mkdir(exist_ok=False)
    total=0
    with ZipFile(path) as z:
        inventory(z.namelist(),files)
        for key,sig in files.items():
            p=dest/key
            require(p.resolve().is_relative_to(dest.resolve()),key)
            p.parent.mkdir(exist_ok=True,parents=True)
            h=hashlib.sha256()
            with z.open(key) as src,p.open('xb') as sink:
                while b:=src.read(1048576):
                    h.update(b)
                    total+=len(b)
                    sink.write(b)
            require(h.hexdigest()==sig,key)
    require(total==6810891419,'unpacked size')
    print('LOWER ZIP PASS',SHA256,len(files),'members',total,'unpacked bytes')

if __name__=='__main__':
    if sys.argv[1:]==['--self-test']:self_test()
    elif len(sys.argv)==3:unpack(Path(sys.argv[1]),Path(sys.argv[2]))
    else:raise SystemExit('expected ZIP and new directory, or --self-test')
