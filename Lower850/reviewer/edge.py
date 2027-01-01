"""Exact-integer spot checks of the narrowest recorded margins.

Locate the indicated subleaf using the production traversal. Rebuild its area
inequality using large Python integers, without C determinant arithmetic,
Q55 rounding of pose coefficients, or the C cube minimization.  Reuse the
quadrant-reduced trigonometric enclosure from direct.py and the trial samples.
"""
import argparse, collections, hashlib, json, os, struct, sys
from pathlib import Path
from direct import sc, S, ERR, Q, require
F=200*Q*S**2
F2=F*F
BUDGET=64*ERR*F2//S
ZERO=(0,0)
def det(a,b):return a[0]*b[1]-a[1]*b[0]
def add(a,b):return a[0]+b[0],a[1]+b[1]
def times(a,q):return a[0]*q,a[1]*q
def mix(a,b,scale=1):
    for i,u in b.items():a[i]+=u*scale
def cross(a,b):
    c=collections.Counter()
    for i,x in a.items():
        for j,y in b.items():
            require((i&j)==0,'not multi-affine')
            c[i|j]+=det(x,y)
    return c
def lower(p):
    return p[0]-sum(abs(v) for k,v in p.items() if k)
def range1(a):
    l,r,d,k=a
    require(-16<=l<r<=48 and 0<=d<=32 and 0<=k<1<<d,'invalid dyadic axis')
    x=(l<<d)+(r-l)*k
    return x,x+r-l,32<<d
def translation(a,lim):
    x,y,t=range1(a)
    require(F%(100*t)==0,'translation scale')
    s=lim*(F//(100*t))
    a,b=(x+y-t)*s,(y-x)*s
    require((abs(a)+b)*1000<201*F and b>0,'translation range')
    return a,b
def rotor(a,period):
    x,y,t=range1(a)
    require(0<=x<y<=t and period>=1,'angular range')
    m=2*t*period
    c,s=sc(x+y,m)
    u,v=sc(y-x,m)
    d=min(2*S,S-u+ERR)
    e=S if 4*(y-x)>=m else min(S,v+ERR)
    require(0<=d<=2*S and 0<=e<=S,'rotation')
    return c,s,d,e
def data_rows(data,multi):
    n=data[0] if multi else data[0]-32
    require(1<=n<=(96 if multi else 64),'columns')
    pos=1
    for _ in range(n):
        if multi:
            w,m,h=struct.unpack_from('<IBB',data,pos);pos+=6
        else:
            m=data[pos];pos+=1;h=0
            if n==1:w=1
            else:w,=struct.unpack_from('<I',data,pos);pos+=4
        require(w>0 and 2<=m<=64 and h<=m,'fan header')
        parts=[]
        for _ in range(m):
            a,b=struct.unpack_from('<HH',data,pos);pos+=4
            parts.append((a>>11,a&2047,b))
        changes={}
        prev=-1
        for _ in range(h):
            edge,k=struct.unpack_from('<BH',data,pos);pos+=3
            require(prev<edge<m,'insertion index')
            changes[edge]=k;prev=edge
        yield w,parts,changes
    require(pos==len(data),'unused data')
def cube(p):
    """Exact signed minimum, by variable elimination with a cutoff."""
    count=0
    def minimize(p,cap):
        nonlocal count
        count+=1
        c=p.get(0,0)
        terms={k:v for k,v in p.items() if k and v}
        low=c-sum(abs(v) for v in terms.values())
        if cap is not None and low>=cap:return cap
        # Without quadratic terms the elementary lower bound is attained.
        penalty=collections.Counter()
        for k,v in terms.items():
            if k&(k-1):
                bit=k&-k;other=k^bit
                require(other.bit_count()==1,'degree above two')
                penalty[bit]+=abs(v);penalty[other]+=abs(v)
        if not penalty:return low
        bit=max(penalty,key=lambda i:(abs(terms.get(i,0))>=penalty[i],penalty[i]))
        lin=terms.get(bit,0)
        sign=1 if lin<=0 else -1
        def child(s):
            out=collections.Counter({0:c})
            for mask,val in terms.items():
                if mask&bit:out[mask^bit]+=s*val
                else:out[mask]+=val
            return out
        first=minimize(child(sign),cap)
        if abs(lin)>=penalty[bit] or first==low:return first
        return minimize(child(-sign),first)
    return minimize(p,None),count

class Area:
    def __init__(self,catalog,ids,b):
        self.P=[];self.G=[];self.rot=[];self.shift=[];self.mem={}
        for i,id in enumerate(ids):
            p,g,s=catalog[id]
            self.P.append(p);self.G.append(g)
            j=3*i-4
            self.rot.append(rotor(b[j],s['div']) if i>=2 else (S,0,0,0))
            if i:
                x,u=translation(b[j+1],s['lim']);y,v=translation(b[j+2],s['lim'])
                self.shift.append({0:(x,y),1<<(4*i):(u,0),1<<(4*i+1):(0,v)})
            else:self.shift.append({0:ZERO})
        self.inserts=0
    def point(self,i,k):
        if (i,k) not in self.mem:
            x,y=self.P[i][k];c,s,d,e=self.rot[i]
            u,v=c*x-s*y,s*x+c*y
            r={0:times((u,v),100*(2*S-d))}
            if i>=2:
                r[1<<(4*i+2)]=times((u,v),100*d)
                r[1<<(4*i+3)]=times((-v,u),200*e)
            z=dict(self.shift[i]);z.update(r)
            z[0]=add(r[0],self.shift[i][0])
            ref=add(z[0],z.get(1<<(4*i+2),ZERO))
            self.mem[i,k]=(r,z,ref)
        return self.mem[i,k]
    def fan(self,parts,changes):
        p=collections.Counter()
        turns=0
        def wind(x,y):
            nonlocal turns
            require(det(x,y)>BUDGET,'angular order')
            if x[1]<0<=y[1]:turns+=1
        for j,(a,l,h) in enumerate(parts):
            k,u,_=parts[(j+1)%len(parts)]
            require(0<=a<6 and a!=k and l<len(self.P[a]) and h<len(self.P[a]),'base sector')
            v=self.P[a]
            q=l
            while q!=h:
                m=(q+1)%len(v)
                wind(self.point(a,q)[2],self.point(a,m)[2])
                p[0]+=det(v[q],v[m])*(F//Q)**2+self.G[a][q]*(F2//Q)
                q=m
            r,x,xx=self.point(a,h)
            mix(p,cross(self.shift[a],r));mix(p,cross(self.shift[a],self.point(a,l)[0]),-1)
            p[0]-=2*BUDGET
            _,z,zz=self.point(k,u)
            wind(xx,zz)
            old=cross(x,z)
            width=lower(old)-BUDGET
            require(width>0,'bridge orientation')
            mix(p,old);p[0]-=BUDGET
            if j in changes:
                self.inserts+=1
                _,y,_=self.point(6,changes[j])
                left=cross(x,y);right=cross(y,z)
                f,g=lower(left)-BUDGET,lower(right)-BUDGET
                a0=max(0,1+(-1024*f)//width)
                a1=max(0,1+(-1024*g)//width)
                require(1024*f+a0*width>0 and 1024*g+a1*width>0,'sector clipping')
                den=1024+a0+a1
                delta=collections.Counter()
                mix(delta,left);mix(delta,right);mix(delta,old,-1)
                for ix,val in delta.items():p[ix]+=(1024*val)//den
                p[0]-=3*BUDGET+len(delta)
        require(turns==1,'winding number')
        return p
    def prove(self,data,multi):
        n=0;w=0;poly=collections.Counter()
        for q,row,changes in data_rows(data,multi):
            n+=1
            mix(poly,self.fan(row,changes),q);w+=q
        p,calls=cube(poly)
        return dict(python_numerator=p*Q//(w*F2),columns=n,inserts=self.inserts,sign_nodes=calls)

def test_cube():
    # Independent finite explicit sums, including zero-field and tied cases.
    import itertools
    checks=0
    for n in range(2,9):
        for j in range(16):
            terms={0:28}
            for a in range(n):
                terms[1<<a]=((j+3)*(a+2))%7-3 if j else 0
                for k in range(a):terms[(1<<a)|(1<<k)]=((a+5)*(k+3)+j)%9-4
            m=cube(terms)[0]
            brute=min(sum(v*(-1 if (k&mask).bit_count()%2 else 1)for k,v in terms.items()) for mask in range(1<<n))
            require(m==brute,'cube cross-check')
            checks+=1
    return checks

def main():
    args=argparse.ArgumentParser()
    args.add_argument('--base',default='../lower')
    args.add_argument('--patch',default='patch')
    args.add_argument('--trace',default='traces')
    args.add_argument('--report',default='result.json')
    opts=args.parse_args()
    fixture=Path(__file__).with_name('twin-fixture36.json').resolve()
    base=Path(opts.base).resolve()
    sys.path.insert(0,str(base))
    os.chdir(base)
    from twin import ReplayTwin,readweak,bodies,read_table,GUARD,sha,DIGEST
    class Locate(ReplayTwin):
        def sub(self,t,b,src,i,k,depth=0):
            before=self.least
            super().sub(t,b,src,i,k,depth)
            op=t[0]
            if op in ('W','B','D') and self.least<before:
                data=src if op=='D' else bytes.fromhex(t[1])
                self.record=op,b,data,self.big.extra if op=='B' else None,depth
    catalog=bodies()
    table=read_table()[1]
    records=[]
    meta=json.loads(Path(opts.report).read_bytes())
    trace=Path(opts.trace)
    require(meta['domain']==DIGEST and sha(trace/'audit.json')==meta['audit_digest'],'audit binding')
    audit=json.loads((trace/'audit.json').read_bytes())
    require(audit['cert']==DIGEST and audit['unresolved']==0,'audit coverage')
    require(meta['verified_numerator']==min(meta['min_patch'],meta['raw_min']),'minimum')
    require(meta['twice_den']==2*Q and meta['verified_numerator']*10**6>meta['target']*2*Q,'fraction')
    def check_case(which,i,k,level,want,expected=None,t=None):
        require(type(i) is int and type(k) is int and 0<=i<55 and k>0,'area key')
        require(sha(trace/f'block-{i:02}.json')==audit['blocks'][i],'trace digest')
        require(t is None if which=='minimum retained' else type(t) is list and t,'missing patch tree')
        _,old,_,b,buf=next(q for q in readweak(opts.trace,i,GUARD) if q[0]==k)
        ids=(0,1,2,3,4+table[i][3],4+table[i][4])
        if t is not None:
            s=Locate(level)
            s.e.bind(table[i])
            s.sub(t,b,buf,i,k)
            primary=s.least
            op,b,buf,extra,depth=s.record
            if extra is not None:ids=ids+(extra,)
        else:
            primary=old
            op,extra,depth='raw',None,0
        if expected is not None:require(primary==expected,('record does not agree',primary,expected))
        info=Area(catalog,ids,b).prove(buf,op=='B')
        info.update(box=b,case=which,block=i,leaf=k,op=op,depth=depth,primary_numerator=primary,
                    requested_numerator=want,trial=extra,sha256=hashlib.sha256(buf).hexdigest())
        require(info['python_numerator']>=want,('Python area check',info))
        records.append(info)
    j,k,d=meta['where']
    pp=Path(opts.patch)/f'f{j:02}.jsonl'
    require(sha(pp)==meta['inputs']['patches'][pp.name],'patch digest')
    with pp.open('rb') as f:
        t=next(json.loads(line)[1] for line in f if int(line[1:line.index(b',')])==k)
    check_case('minimum on patch',j,k,meta['target'],meta['min_patch'],meta['min_patch'],t)
    require(records[-1]['depth']==d,'patch depth')
    if meta['retained']:
        require(meta['retained']>0 and len(meta['raw_arg'])==2,'raw argument')
        j,k=meta['raw_arg']
        check_case('minimum retained',j,k,meta['target'],meta['raw_min'],meta['raw_min'])
    else:
        require(meta['raw_arg']==['screened_by_guard'] and meta['raw_min']==GUARD*2*Q//10**6+1,'raw sentinel')
    k,t=json.loads(fixture.read_bytes())
    check_case('repeated trial',36,k,838500,838500*2*Q//10**6+1,t=t)
    print(json.dumps(dict(checked=records,denominator=2*Q,sign_tests=test_cube()),indent=2))
if __name__=='__main__':main()
