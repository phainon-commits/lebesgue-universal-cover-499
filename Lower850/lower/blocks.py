"""Streaming H8C reader with bounded memory. No third-party dependencies."""
import hashlib, lzma, struct, os, json, sys
from pathlib import Path
from datetime import datetime, timezone
CERT = Path('dominio_838300.h8c')
DIGEST = 'f2070928b27abbf47914b42616c95200bd1b72deb307df1422796c2ed982ee37'
QUANTUM = 1<<17
def now():
    return datetime.now(timezone.utc).isoformat(timespec='milliseconds')

def check(claim, label='invalid'):
    if not claim: raise ValueError(label)

def pin(path=CERT):
    with open(path, 'rb') as f:
        check(hashlib.file_digest(f,'sha256').hexdigest()==DIGEST,'wrong certificate')

def read_table(path=CERT):
    with open(path,'rb') as f:
        check(f.read(8)==b'H8CERT1\n')
        n=struct.unpack('<I', f.read(4))[0]
        check(n<=5000)
        h=json.loads(f.read(n))
        check((h['format'],h['ext1'],h['rho1'],h['target'],h['roots'],h['blocks'])==
              ('H8C-1',128,72050,838300,12,55))
        off=f.tell()+76*h['blocks']
        table=[]
        for i in range(h['blocks']):
            d=f.read(76)
            a,b=struct.unpack_from('<HH',d)
            check(0<=a<len(h['bodies']) and 0<=b<len(h['bodies']) and a!=b)
            reg=tuple(struct.iter_unpack('<bbBI',d[4:60]))
            comp,raw=struct.unpack_from('<QQ',d,60)
            check(1<=comp<1<<28 and 1<=raw<1<<30)
            table.append((off,comp,raw,a,b,reg))
            off+=comp
        check(os.path.getsize(path)==off+8,'certificate size')
        f.seek(off)
        check(f.read()==b'H8CFIN1\n')
    return h,table

def stream(rec,path=CERT):
    off,count,raw=rec[:3]
    with open(path,'rb') as f:
        f.seek(off)
        dec=lzma.LZMADecompressor(format=lzma.FORMAT_XZ,memlimit=18<<20)
        while count or not dec.needs_input:
            if dec.eof: break
            if dec.needs_input:
                s=f.read(min(QUANTUM,count))
                check(len(s)>0,"certificate ends early")
                count-=len(s)
            else:
                s=b''
            data=dec.decompress(s,max_length=QUANTUM)
            raw-=len(data)
            check(raw>=0)
            if data: yield data
        check(not count and dec.eof and not dec.unused_data and not raw,'bad block')

def skip(buf,p):
    tag=buf[p]
    p+=1
    if tag<14: return p
    if tag==14: return p+4
    if tag==15: return p+1
    check(33<=tag<=96)
    for _ in range(tag-32):
        runs=buf[p]
        check(2<=runs<=64)
        p+=(1 if tag==33 else 5)+4*runs
    return p

def tree(rec,max_bytes=16800):
    buf=b''
    p=0
    for packet in stream(rec):
        buf=buf[p:]+packet
        p=0
        while p+max_bytes<=len(buf):
            end=skip(buf,p)
            yield buf[p:end]
            p=end
    while p<len(buf):
        end=skip(buf,p)
        check(end<=len(buf))
        yield buf[p:end]
        p=end

REG=(1426015,365055480,78852659,28736459,13520734,7405424)
def stats(h,rec,nf=999999999):
    sizes=[1536,192,320,448]+[64*h['bodies'][i].get('n',5) for i in rec[3:5]]
    bonus=list(REG[:4])+[REG[4+i] if i<2 else 0 for i in rec[3:5]]
    best,leafs,fans=10**15,0,0
    import collections
    hist=collections.Counter()
    example={}
    for buf in tree(rec):
        nfans=buf[0]-32
        if nfans<1: continue
        p=1
        wt=ga=0
        for _ in range(nfans):
            m=buf[p]
            p+=1
            w=1
            if nfans>1:
                w=struct.unpack_from('<I',buf,p)[0]
                p+=4
            g=0
            for a,b in struct.iter_unpack('<HH',buf[p:p+4*m]):
                i,j=divmod(a,2048)
                g+=bonus[i]*((b-j)%sizes[i])
            p+=4*m
            ga+=g*w
            wt+=w
        check(p==len(buf))
        leafs+=1
        fans+=nfans
        v=ga//wt
        if v<best: best=v;example=(leafs,buf.hex()[:140])
        hist[min(v//10**8,100)]+=1
        if leafs>=nf: break
    return [leafs,fans,best,example,sorted(hist.items())[:15]]

if __name__=='__main__':
    h,rr=read_table()
    for i in map(int,sys.argv[1:]):
        print(i,stats(h,rr[i],8000))
