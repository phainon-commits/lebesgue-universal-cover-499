"""Frontier records derived by audit.py, streamed in leaf order."""
from audit import *
def readweak(folder,i,level=838400,checkhash=True):
    p=Path(folder)/f'block-{i:02}.json'
    r=json.loads(p.read_text())
    pp=p.with_suffix('.bin')
    if checkhash: check(sha(pp)==r['trace'])
    with pp.open('rb') as f:
        for j in range(r['weak']):
            raw=HEADER.unpack(f.read(HEADER.size))
            k,b,g,l=raw[:4]
            data=f.read(l)
            check(len(data)==l)
            if b*10**6>=2*Q*level:continue
            yield k,b,g,[raw[j:j+4] for j in range(4,len(raw),4)],data
        check(not f.read(1))
def polies(buf):
    p=1
    for _ in range(buf[0]-32):
        n=buf[p]
        p+=1
        w=1
        if buf[0]!=33:
            w=struct.unpack_from('<I',buf,p)[0]
            p+=4
        yield w,[(a//2048,a%2048,b) for a,b in struct.iter_unpack('<HH',buf[p:p+4*n])]
        p+=4*n
    check(p==len(buf))
def show(folder,i,n=1,level=838303):
    for k,b,g,box,buf in itertools.islice(readweak(folder,i,level),n):
        print('k',k,b/(2*Q),g/(2*Q),'fans',buf[0]-32)
        print('box',' '.join(f'{(l+h)*16/DEN:g}+/-{(h-l)*16/DEN:g}' for l,h in endpoints(box)))
        for w,r in list(polies(buf))[:3]:
            print(w,' '.join(f'{i}-{l}:{h}' for i,l,h in r))
if __name__=='__main__':
    show('pass2',*map(int,sys.argv[1:]))
