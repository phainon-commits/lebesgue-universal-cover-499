"""A streaming, independent verifier for the H8C-1 subdivision and witnesses.
No third-party checker is invoked.  Run from this folder with python -B -E -s -S.
"""
import ctypes as ct
from functools import lru_cache
from pathlib import Path
import itertools, json, os, sys, time, math
from fractions import Fraction as F
from blocks import tree,read_table,now,pin,check,struct,DIGEST
from bodies import Q,U,PI,ray,bodies,BASE
I=ct.c_longlong
IntP=ct.POINTER(I)
Pose=I*48
DOMAIN=( (-4,260),)*2+((0,256),)*6
DEN=1<<44
def limits(z):
    l,r,e,k=z
    check(0<=e<=32 and 0<=k<(1<<e) and -16<=l<r<=48)
    d=1<<e
    return (((l*d+(r-l)*k)*DEN)//(32*d),((l*d+(r-l)*(k+1))*DEN)//(32*d))
def endpoints(root):
    return tuple(limits(z) for z in root)
def included(piece,domain):
    return all(a<=x<y<=b for (x,y),(a,b) in zip(piece,domain)) and len(piece)==len(domain)
def volume(box):
    return math.prod(b-a for a,b in box)
def partition(table):
    check(len(table)==55)
    regions=[endpoints(rec[-1]) for rec in table]
    room=tuple((a*DEN//256,b*DEN//256) for a,b in DOMAIN)
    for i,b in enumerate(regions):
        check(included(b,room),'block out of bounds')
        if i<12:
            for j in range(i):
                check(any(y<=l or x>=r for (x,y),(l,r) in zip(b,regions[j])),'overlap')
    check(sum(map(volume,regions[:12]))==volume(room),'gap')
    check(7*(2*260-256)*10**6>=72050*100*256)
    return regions
def outside(box,i,lim):
    nums=[]
    for j in (3*i-3,3*i-2):
        a,b=limits(box[j])
        nums.append(max(0,2*a-DEN,DEN-2*b))
    cutoff=72050 if i==1 else 10000*lim
    return (10000*lim)**2*sum(x*x for x in nums)>=(cutoff*DEN)**2

@lru_cache(4096)
def pose(ax,v,z):
    l,r,e,k=z
    b=1<<e
    mid=2*b*l+(r-l)*(2*k+1)
    den=32*b
    if not ax:
        x=Q*v*(mid-den)//(100*den)
        w=Q*v*(r-l)//(100*den)+2
        check((abs(x)+w)*1000 < 201*Q)
        return x,w
    den*=v
    c,s=ray(mid,den)
    co,si=ray(r-l,den)
    check(0<r-l<=den and 0<=mid<=2*den)
    d=min(Q,(U-co)*Q//(2*U)+2)
    e=Q if 2*(r-l)>=den else min(Q,si*Q//U+2)
    check(0<=d<=Q and 0<=e<=Q and abs(c)<=U+10**8 and abs(s)<=U+10**8)
    return c*Q//U,s*Q//U,d,e

def split(b,q):
    l,r,e,k=b
    check(e<32)
    return l,r,e+1,2*k+q

class Engine:
    def __init__(self,name='engine'):
        lib=ct.CDLL(str(Path(name+('.dll' if os.name=='nt' else '.so')).resolve()))
        self.lib=lib
        lib.put.argtypes=[ct.c_int,ct.c_int,IntP,IntP]
        lib.calc.argtypes=[ct.c_char_p,ct.c_int,IntP,I,IntP]
        self.f=lib.calc
        self.v=Pose()
        self.out=(I*2)()
    def bind(self,rec):
        bb=bodies()
        self.sel=(0,1,2,3,rec[3]+4,rec[4]+4)
        self.types=[]
        self.lim=[]
        for i,id in enumerate(self.sel):
            pts,g,s=bb[id]
            n=len(pts)
            check(self.lib.put(i,n,(I*(2*n))(*itertools.chain.from_iterable(pts)),(I*n)(*g))==1)
            self.lim.append(s['lim'])
            if i>=2:self.types.append((1,s['div'],i*8+4))
            if i:
                self.types.append((0,s['lim'],i*8))
                self.types.append((0,s['lim'],i*8+1))
            self.v[8*i+4]=Q
        check(len(self.types)==14)
        self.prev=[None]*14
    def update(self,box):
        v=self.v
        for j,b in enumerate(box):
            if self.prev[j]==b:continue
            self.prev[j]=b
            angle,coef,t=self.types[j]
            if angle:
                v[t:t+4]=pose(1,coef,b)
            else:
                v[t],v[t+2]=pose(0,coef,b)
    def check(self,box,data,cut):
        self.update(box)
        ok=self.f(data,len(data),self.v,cut,self.out)
        if ok<0: raise ValueError(('engine',ok))
        if ok==0:return 0,0
        return self.out[0],self.out[1]

def leaves(idx,rec,regions,engine,counts):
    init=list(rec[-1])+[(0,32,0,0)]*6
    stack=[init]
    for buf in tree(rec):
        box=stack.pop()
        op=buf[0]
        if op<14:
            wide=box[op]
            hi=box.copy()
            hi[op]=split(wide,1)
            box[op]=split(wide,0)
            stack.append(hi)
            stack.append(box)
            counts[0]+=1
        elif op==14:
            k=struct.unpack_from('<I',buf,1)[0]
            check(idx<k<len(regions) and included(endpoints(box[:8]),regions[k]),'bad link')
            counts[1]+=1
        elif op==15:
            i=buf[1]
            check(0<i<6 and outside(box,i,engine.lim[i]),'bad cutoff')
            counts[2]+=1
        else:
            check(33<=op<=96)
            counts[3]+=1
            counts[4]+=op-32
            yield box,buf
    check(not stack,'missing leaves')
