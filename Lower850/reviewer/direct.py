"""Direct proof from H8C bytes, without the production trace or search code."""
from frontier_check import CERT, TOTALS, table, body_limits, AXIS, TABLE, UNIT, Q2, sha, require, extent, contains, read_exact
from frontier_twin import TwinTraversal
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import ctypes as ct
import json, itertools, math, lzma, os, sys, time, argparse
ROOT=Path(__file__).resolve().parent.parent
L=ROOT/'lower'
S=1<<128
Q=1<<55
ERR=1<<12
I=ct.c_longlong
IP=ct.POINTER(I)
def pi_unit():
    def atan(q):
        ds=[F((-1)**k,(2*k+1)*q**(2*k+1)) for k in range(48)]
        return sum(ds),sum(ds[:-1])
    a,b=atan(5);c,d=atan(239)
    low,high=16*a-4*d,16*b-4*c
    n=low*S//1
    require(n<high*S<n+1 and 3*S<n<4*S,'pi bounds')
    require(math.factorial(56)>S,'truncation error')
    return n
P=pi_unit()
def near(p,d):
    return (2*p+d)//(2*d)
def ceildiv(p,d):
    return -(-p//d)
@lru_cache(32768)
def sc(num,den):
    # cos, sin of 2*pi*num/den. Reduce by the nearest multiple of pi/2.
    r=near(4*num,den)
    x=near((4*num-r*den)*P,2*den)
    require(abs(x)<S,'argument')
    xx=x*x
    c=s=S
    for k in range(54,0,-2):
        c=S-(xx*c//(S*S*k*(k-1)))
        s=S-(xx*s//(S*S*k*(k+1)))
    s=near(s*x,S)
    return ((c,s),(-s,c),(-c,-s),(s,-c))[r%4]
@lru_cache(65536)
def axis_data(div,a):
    u,v,d,j=a
    n=32<<d
    low=(u<<d)+(v-u)*j
    high=low+(v-u)
    if div<0:
        h=100*n
        lo=(2*low-n)*(-div)*Q
        hi=(2*high-n)*(-div)*Q
        t=near(lo+hi,2*h)
        w=ceildiv(max(hi-t*h,t*h-lo),h)
        require((abs(t)+w)*1000<201*Q and w>=0,'translation envelope')
        return t,w
    m=div*2*n
    r,s=sc(low+high,m)
    c,b=sc(high-low,m)
    # The half-width is 2*pi*(high-low)/m.
    u=min(Q,ceildiv((S-c+ERR)*Q,2*S))
    v=Q if 4*(high-low)>=m else min(Q,ceildiv((b+ERR)*Q,S))
    require(0<=u<=Q and 0<=v<=Q,'rotation envelope')
    return near(r*Q,S),near(s*Q,S),u,v
def cutoff(slot,box,lim):
    t=F(lim,100)
    distance=0
    for left,right in extent(box[3*slot-3:3*slot-1]):
        distance+=(max(0,2*left-1,1-2*right)*t)**2
    return distance>=(F(7205,100000) if slot==1 else t)**2
class Second:
    def __init__(self,lib,frames,num):
        self.num=num
        self.lib=ct.CDLL(str(lib.resolve()))
        self.lib.put.argtypes=[ct.c_int,ct.c_int,IP,IP]
        self.ordinary=self.lib.calc
        self.augmented=self.lib.augmented
        for op in [self.ordinary,self.augmented]:
            op.argtypes=[ct.c_char_p,ct.c_int,IP,I,IP]
        self.v=(I*56)()
        self.out=(I*2)()
        self.catalog=frames
        self.points=[((I*(2*len(p)))(*itertools.chain.from_iterable(p)),(I*len(g))(*g))for p,g,s in frames]
    def load(self,slot,kind):
        p,g=self.points[kind]
        require(self.lib.put(slot,len(g),p,g)==1,'independent body binding')
        meta=self.catalog[kind][2]
        shift,period=meta['lim'],meta['div']
        self.v[8*slot:8*slot+8]=[0,0,0,0,Q,0,0,0]
        if slot==0:return
        start=3*slot-4
        if slot>=2:
            self.args[start]=(8*slot+4,period)
            self.cached[start]=None
        for j in [0,1]:
            self.args[start+1+j]=(8*slot+j,-shift)
            self.cached[start+1+j]=None
    def block(self,ids):
        self.args=[None]*17;self.cached=[None]*17;self.kind=None
        self.ids=ids
        for j,i in enumerate(ids):self.load(j,i)
    def value(self,box,data,trial=None):
        if trial is not None and self.kind!=trial:
            self.load(6,trial);self.kind=trial
        prev=self.cached
        v=self.v
        for j,a in enumerate(box):
            if a==prev[j]:continue
            pos,div=self.args[j]
            t=axis_data(div,a)
            if div<0:v[pos],v[pos+2]=t
            else:v[pos:pos+4]=t
            prev[j]=a
        call=self.ordinary if trial is None else self.augmented
        code=call(data,len(data),v,self.num-1,self.out)
        require(code==1,('independent arithmetic or geometry rejection',self.ids,trial,code,box))
        return self.out[0]
    def __call__(self,op,box,data,trial):
        require(op in ('B','D','W'),'unsupported patch variant')
        value=self.value(box,data,trial if op=='B' else None)
        require(value>=self.num,('insufficient auxiliary proof',op,trial,value,self.num,box))
        return value
def rawblocks(f,blocks):
    f.seek(8)
    n=int.from_bytes(read_exact(f,4),'little')
    f.seek(n,1)
    info=[]
    for ids,expected in blocks:
        a,b,axes,length,expanded=TABLE.unpack(read_exact(f,TABLE.size))
        box=tuple(AXIS.iter_unpack(axes))
        require((a+4,b+4)==ids and extent(box)==expected,'root binding')
        info.append((box+(UNIT,)*6,length,expanded))
    return info
def packets(source,packed_size,unpacked_size):
    step=1<<18
    decoder=lzma.LZMADecompressor(format=lzma.FORMAT_XZ,memlimit=18<<20)
    left=packed_size
    total=0
    while not decoder.eof:
        block=b''
        if decoder.needs_input:
            require(left>0,'short compressed block')
            block=read_exact(source,min(step,left))
            left-=len(block)
        piece=decoder.decompress(block,max_length=step)
        total+=len(piece)
        require(total<=unpacked_size,'overlong raw packet')
        if piece:yield piece
    require(total==unpacked_size and not left and not decoder.unused_data,'compressed block boundary')
def nodes(source,packed_size,unpacked_size):
    cache=b''
    for part in itertools.chain(packets(source,packed_size,unpacked_size),[None]):
        if part is not None:cache+=part
        stop=len(cache) if part is None else len(cache)-16800+1
        pos=0
        while pos<stop:
            a=pos
            tag=cache[pos]
            pos+=1
            if tag<14:
                yield tag,None
                continue
            if tag==14:pos+=4
            elif tag==15:pos+=1
            else:
                require(33<=tag<=96,'unknown proof item')
                skip=1 if tag==33 else 5
                for _ in range(tag-32):
                    runs=cache[pos]
                    require(2<=runs<=64,'malformed runs')
                    pos+=4*runs+skip
            require(pos<=len(cache),'incomplete record')
            yield tag,cache[a:pos]
        cache=cache[pos:]
    require(not cache,'trailing bytes')
def patches(stream):
    k=0
    for raw in stream:
        entry=json.loads(raw)
        require(type(entry)==list and len(entry)==2 and type(entry[0]) is int and k<entry[0],'patch order')
        k=entry[0]
        yield entry
def prove_block(f,rec,blocks,regions,index,branch,engine,extra):
    root,length,expanded=rec
    frames=(0,1,2,3)+blocks[index][0]
    engine.block(frames)
    todo=[root]
    change=patches(extra)
    next_id,tree=next(change,(None,None))
    cuts=links=offsets=leaves=pieces=auto=changed=0
    for op,raw in nodes(f,length,expanded):
        if not (cuts+links+offsets+leaves)%1024:
            from guard66 import stop as _stop66
            _stop66()
        box=todo.pop()
        if op<14:
            a,b,d,j=box[op]
            require(d<32,'excessive split')
            left,right=box[:op],box[op+1:]
            todo.append(left+((a,b,d+1,2*j+1),)+right)
            todo.append(left+((a,b,d+1,2*j),)+right)
            cuts+=1
        elif op==14:
            h=int.from_bytes(raw[1:],'little')
            require(index<h<55 and contains(regions[h],extent(box[:8])),'lost projection')
            links+=1
        elif op==15:
            t=raw[1]
            require(0<t<6 and cutoff(t,box,engine.catalog[frames[t]][2]['lim']),'lost offset')
            offsets+=1
        else:
            leaves+=1
            pieces+=op-32
            if leaves==next_id:
                try:branch.walk(tree,box,raw)
                except (ValueError,IndexError) as ex:
                    raise ValueError(('unproved subtree',index,leaves))from ex
                changed+=1
                next_id,tree=next(change,(None,None))
            else:
                v=engine.value(box,raw)
                if v<engine.num:
                    require(branch.auto_link(box),('insufficient base witness',index,leaves,v,engine.num))
                    auto+=1
    require(not todo and cuts+1==links+offsets+leaves and next_id is None,'tree exhaustion')
    require(changed+branch.counts['split']==sum(branch.counts[k] for k in ('link','B','W','D')),'binary ledger')
    return (cuts,links,offsets,leaves,pieces),auto,changed
def main():
    from pathlib import Path as _GuardPath66
    import sys as _guard_sys66
    _guard_sys66.path.insert(0, str(_GuardPath66(__file__).resolve().parent.parent))
    from guard66 import require_guard as _require_guard66
    _require_guard66()
    parser=argparse.ArgumentParser()
    parser.add_argument('--source',type=Path,default=L)
    parser.add_argument('--patch',type=Path,default=L/'patch')
    parser.add_argument('--library',type=Path,default=L/('second.dll' if os.name=='nt' else 'second.so'))
    parser.add_argument('--numerator',type=int,required=True)
    parser.add_argument('--sample',type=int,choices=range(55),default=None)
    options=parser.parse_args()
    begin=time.perf_counter()
    lib=options.library.resolve()
    digest=sha(lib)
    domain=options.source.resolve()
    cert=domain/'dominio_838300.h8c'
    patch=options.patch.resolve()
    n=options.numerator
    require(838300*Q2<n*10**6 and n<=60462302178126687 and sha(cert)==CERT,'domain')
    os.chdir(domain)
    sys.path.insert(0,str(domain))
    from bodies import bodies
    info,blocks=table(cert)
    regions=[b for _,b in blocks]
    sizes=body_limits(info)
    frames=bodies()
    require(len(frames)==24 and [len(p) for p,g,s in frames]==sizes,'body sizes')
    engine=Second(lib,frames,n)
    totals=(0,)*5
    proof=Counter();automatic=extra=0
    with cert.open('rb') as f:
        records=rawblocks(f,blocks)
        for i,r in enumerate(records):
            if options.sample is not None and i!=options.sample:
                f.seek(r[1],1)
                continue
            t=TwinTraversal(i,regions,sizes,(0,1,2,3)+blocks[i][0],engine)
            with (patch/f'f{i:02}.jsonl').open('rb') as g:
                counts,a,b=prove_block(f,r,blocks,regions,i,t,engine,g)
            automatic+=a;extra+=b
            proof.update(t.counts)
            proof['extended']+=sum(t.trials.values())
            proof['reused']+=sum(t.twins.values())
            totals=tuple(x+y for x,y in zip(totals,counts))
            print('direct',i,totals[3],extra,round(time.perf_counter()-begin,2),file=sys.stderr,flush=True)
        require(f.read()==b'H8CFIN1\n','H8C footer')
    if options.sample is None:require(totals==TOTALS,'total counts')
    require(sha(cert)==CERT and sha(lib)==digest,'input changed during proof')
    print(json.dumps(dict(full=options.sample is None,sample=options.sample,library=digest,counts=totals,
            numerator=n,denominator=Q2,extra=extra,automatic=automatic,proof=proof,
            seconds=round(time.perf_counter()-begin,3)),sort_keys=True,indent=2))
if __name__=='__main__':main()
