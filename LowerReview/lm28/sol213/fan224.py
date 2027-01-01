"""Rebuild a single edge polynomial independently of Area.fan.

Read the trial catalogue and dyadic box as inputs. The proposed rotated
integers are checked by separate fixed-precision alternating enclosures.
No DLL, filesystem, floating point or area-kernel calls.
"""
from functools import lru_cache

Q=1<<55
S=1<<128
U=1<<192
E=4096
F=200*Q*S*S
F2=F*F
DEBIT=64*E*(F2//S)


def need(ok,reason):
    if not ok:raise ValueError(reason)


def ceil(a,b):
    return -((-a)//b)


def inverse(q):
    # Alternating partial sums of arctan(1/q) through terms 63 and 64.
    scale=U<<16
    lower=upper=0
    for k in range(65):
        d=(2*k+1)*q**(2*k+1)
        if k%2:
            lower-=ceil(scale,d)
            upper-=scale//d
        else:
            if k<64:lower+=scale//d
            upper+=ceil(scale,d)
    return lower,upper


def pi():
    lo,hi=inverse(5)
    u,v=inverse(239)
    a,b=16*lo-4*v,16*hi-4*u
    lo,hi=a//65536,ceil(b,65536)
    need(3*U<lo<hi<4*U and hi-lo<=2,'Machin interval')
    return lo,hi


PI=pi()


def taylor(l,r,odd):
    # Absolute arguments in [0,1). Enclose all positive term magnitudes,
    # preserving an odd lower partial sum and the next even upper sum.
    need(0<=l<=r<U and odd in (0,1),'small angle')
    a,b=(l,r) if odd else (U,U)
    lower=upper=0
    for k in range(41):
        if k%2:
            lower-=b
            upper-=a
        else:
            if k<40:lower+=a
            upper+=b
        j=2*k+odd+1
        div=j*(j+1)*U*U
        a,b=a*l*l//div,ceil(b*r*r,div)
    need(lower<=upper and upper-lower<256,'Taylor interval')
    return lower,upper


def flip(interval):
    return -interval[1],-interval[0]


@lru_cache(maxsize=64)
def enclose(n,d):
    need(type(n)is type(d)is int and d>0,'angle fraction')
    z=(8*n+d)//(2*d)
    rem=4*n-z*d
    need(2*abs(rem)<=d,'quadrant')
    l=abs(rem)*PI[0]//(2*d)
    h=ceil(abs(rem)*PI[1],2*d)
    c,s=taylor(l,h,0),taylor(l,h,1)
    if rem<0:s=flip(s)
    for _ in range(z%4):c,s=flip(s),c
    return c,s


def angle(sc,n,d):
    pair=sc(n,d)
    need(type(pair)in(tuple,list) and len(pair)==2,'angle proposal')
    for y,(a,b) in zip(pair,enclose(n,d)):
        need(type(y)is int and (y-E)*U<a*S<=b*S<(y+E)*U,'uncertified rotation')
    return pair


def interval(axis):
    l,h,depth,index=axis
    need(all(type(z)is int for z in axis) and -16<=l<h<=48 and
         0<=depth<=32 and 0<=index<2**depth,'dyadic axis')
    den=32*2**depth
    lo=l*2**depth+(h-l)*index
    return lo,lo+h-l,den


def shift(axis,limit):
    l,h,d=interval(axis)
    a,b=divmod((2*l-d)*limit*F,100*d)
    c,e=divmod((2*h-d)*limit*F,100*d)
    need(b==e==0 and (a+c)%2==0 and -201*F<1000*a<1000*c<201*F,'translation')
    return (a+c)//2,(c-a)//2


def plus(u,v):return u[0]+v[0],u[1]+v[1]
def minus(u,v):return u[0]-v[0],u[1]-v[1]
def scaled(s,x):return s*x[0],s*x[1]
def det(u,v):return u[0]*v[1]-u[1]*v[0]


def polynomial(u,v):
    # Exact rectangular differences on 0 and the basis vectors. Keep even
    # zero coefficient positions: the insertion debit counts those as well.
    x,y=u[0],v[0]
    a={k:plus(x,p)for k,p in u.items()if k}
    b={k:plus(y,p)for k,p in v.items()if k}
    need(not a.keys()&b.keys() and all(k>0 and k.bit_count()==1 for k in (*a,*b)),
         'non-affine determinant')
    t=det(x,y)
    out={0:t}
    out.update({i:det(s,y)-t for i,s in a.items()})
    out.update({j:det(x,s)-t for j,s in b.items()})
    for i,s in a.items():
        for j,r in b.items():
            out[i+j]=det(s,r)-t-out[i]-out[j]
    return out


def bridge_bound(p):
    return p[0]-sum(abs(b)for m,b in p.items() if m)-DEBIT


def columns(raw,augmented):
    pos=0
    def read(n):
        nonlocal pos
        a=raw[pos:pos+n]
        need(len(a)==n,'truncated witness')
        pos+=n
        return int.from_bytes(a,'little')
    amount=read(1)-(0 if augmented else 32)
    need(0<amount<=(96 if augmented else 64),'column count')
    for _ in range(amount):
        if augmented:
            weight,size,extra=read(4),read(1),read(1)
        else:
            size=read(1)
            weight=1 if amount==1 else read(4)
            extra=0
        need(weight and 2<=size<=64 and extra<=size,'column shape')
        parts=[]
        for _ in range(size):
            who,start=divmod(read(2),2048)
            end=read(2)
            need(who<6,'base slot')
            parts.append((who,start,end))
        add={}
        last=-1
        for _ in range(extra):
            edge=read(1)
            need(last<edge<size,'bridge order')
            add[edge]=read(2)
            last=edge
        yield weight,parts,add
    need(pos==len(raw),'witness trailing bytes')


def rebuild(catalog,slots,box,raw,augmented,sc):
    need(type(augmented)is bool and len(slots)==6+int(augmented) and
         len(box)in(14,17) and (not augmented or len(box)==17)
         and all(type(i)is int and 0<=i<len(catalog) for i in slots),'pose count')
    bodies=[catalog[i]for i in slots]
    moves=[]
    angles=[]
    checks=0
    for i,(points,bonus,spec) in enumerate(bodies):
        need(len(points)==len(bonus)>0,'shape')
        if i==0:
            moves.append({0:(0,0)})
        else:
            x,r=shift(box[3*i-3],spec['lim'])
            y,t=shift(box[3*i-2],spec['lim'])
            moves.append({0:(x,y),1<<(4*i):(r,0),2<<(4*i):(0,t)})
        if i<2:
            angles.append((S,0,0,0))
        else:
            l,h,d=interval(box[3*i-4])
            div=spec['div']
            need(0<=l<h<=d and type(div)is int and div>0,'angular division')
            m=2*d*div
            c,s=angle(sc,l+h,m)
            u,v=angle(sc,h-l,m)
            a=min(2*S,S-u+E)
            b=S if 4*(h-l)>=m else min(S,v+E)
            need(0<=a<=2*S and 0<=b<=S,'angular enclosure')
            angles.append((c,s,a,b))
            checks+=2

    @lru_cache(maxsize=2048)
    def pose(i,k):
        points=bodies[i][0]
        need(0<=k<len(points),'vertex index')
        x,y=points[k]
        c,s,a,b=angles[i]
        r=(c*x-s*y,c*y+s*x)
        rad={0:scaled(100*(2*S-a),r)}
        if i>=2:
            rad[4<<(4*i)]=scaled(100*a,r)
            rad[8<<(4*i)]=scaled(200*b,(-r[1],r[0]))
        point={**moves[i],**rad,0:plus(moves[i][0],rad[0])}
        mid=plus(moves[i][0],scaled(200*S,r))
        return rad,point,mid

    result={}
    rows=weight=extra=chords=bridges=0
    def charge(m,value):
        result[m]=result.get(m,0)+w*value
    def turn(a,b):
        need(det(a,b)>DEBIT,'reference turn')
        return int(a[1]<0<=b[1])
    for w,parts,add in columns(raw,augmented):
        rows+=1
        weight+=w
        turns=0
        for j,(i,l,h) in enumerate(parts):
            k,index,_=parts[(j+1)%len(parts)]
            vertices,bonus,_=bodies[i]
            size=len(vertices)
            need(i!=k and l<size and h<size,'segment indices')
            # Sum the original directed arc. Rotation preserves each
            # determinant and the translation telescopes to its two ends.
            for a in range(l,h+size*(l>h)):
                z,t=a%size,(a+1)%size
                turns+=turn(pose(i,z)[2],pose(i,t)[2])
                charge(0,det(vertices[z],vertices[t])*(F//Q)**2+bonus[z]*(F2//Q))
                chords+=1
            r,x,X=pose(i,h)
            start=pose(i,l)[0]
            diff={m:minus(r[m],start[m]) for m in r}
            for m,value in polynomial(moves[i],diff).items():charge(m,value)
            charge(0,-2*DEBIT)
            _,z,Z=pose(k,index)
            turns+=turn(X,Z)
            bridge=polynomial(x,z)
            width=bridge_bound(bridge)
            need(width>0,'bridge width')
            for m,value in bridge.items():charge(m,value)
            charge(0,-DEBIT)
            bridges+=1
            if j not in add:continue
            extra+=1
            y=pose(6,add[j])[1]
            left=polynomial(x,y)
            right=polynomial(y,z)
            den=1024
            for other in (left,right):
                bound=bridge_bound(other)
                alpha=max(0,ceil(1-1024*bound,width))
                need(1024*bound+alpha*width>0 and
                     (not alpha or 1024*bound+(alpha-1)*width<=0),'least bridge price')
                den+=alpha
            keys=left.keys()|right.keys()|bridge.keys()
            for m in keys:
                t=left.get(m,0)+right.get(m,0)-bridge.get(m,0)
                charge(m,(1024*t)//den)
            charge(0,-3*DEBIT-len(keys))
        need(turns==1,'reference winding')
    facts=dict(columns=rows,total_weight=weight,inserts=extra,
               chords=chords,bridges=bridges,checked_angles=checks)
    return sorted((m,a)for m,a in result.items()if a),facts
