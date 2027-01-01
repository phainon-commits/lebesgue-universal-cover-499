"""Exact sign minima by affine minorants on a partition of a Boolean cube.

A compact auxiliary certificate for sign222. All routines use integers.
The verifier never calls the generation routine, Gray traversal, edge.py,
a geometric oracle or a shared library. The postprocessing CLI reads only
the selected two coefficient lists in a completed report.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os

METHOD='affine-223/v1'
LIMIT=8
LEAF_BITS=14
Q=1<<55
D=2*Q
F2=(200*Q*(1<<256))**2


def need(ok,why):
    if not ok:raise ValueError(why)


def stop():
    sig=os.getenv('RESEARCH_GUARD_STOP_FILE')
    if sig and Path(sig).exists():raise SystemExit(75)


def bits(mask):
    while mask:
        b=mask&-mask
        yield b
        mask^=b


def data(terms):
    need(type(terms)is list and len(terms)<=407,'polynomial size')
    poly={}
    live=0
    last=-1
    for term in terms:
        need(type(term)in(list,tuple) and len(term)==2,'coefficient pair')
        k,v=term
        need(type(k)is int and last<k<1<<28 and k.bit_count()<=2 and
             type(v)is int and v and v.bit_length()<=4096,'sparse polynomial')
        poly[k]=v
        live|=k
        last=k
    need(live.bit_count()<=22,'too many active signs')
    return poly,live


def oriented(terms,walk):
    poly,live=data(terms)
    d=live.bit_count()
    size=1<<d
    need(type(walk)is dict and all(type(walk[k])is int for k in (
        'active_mask','dimension','visited','ties','minimum','maximum',
        'argmin_negative_mask','sum_values','sum_squares')),'integer walk')
    arg=walk['argmin_negative_mask']
    goal=walk['minimum']
    need((walk['active_mask'],walk['dimension'],walk['visited'])==(live,d,size)
         and 0<=arg and not (arg&~live) and 1<=walk['ties']<=size and goal<=walk['maximum']
         and walk['sum_values']==size*poly.get(0,0) and
         walk['sum_squares']==size*sum(v*v for v in poly.values()),'cube masks or moments')
    # Substitute old signs = reported minimizing signs times new signs.
    switched={k:(-v if (k&arg).bit_count()%2 else v)for k,v in poly.items()}
    need(sum(switched.values())==goal,'reported minimizer is not attained')
    unique=walk['ties']==1
    scale=d+1 if unique else 1
    q={k:scale*v for k,v in switched.items()}
    if unique:
        # Prove (d+1)P + sum_i(z_i-1) >= (d+1)goal. A second
        # minimizer would contradict this stricter claim.
        q[0]=q.get(0,0)-d
        for b in bits(live):q[b]=q.get(b,0)+1
    return q,live,goal*scale,scale


def offer(q,free):
    """Propose multipliers by routing positive fields to negative ones.

    No flow optimality is needed. Even an arbitrary feasible allocation is
    safe because verify() checks all coefficients and every leaf separately.
    """
    load={i:q.get(i,0) for i in bits(free)}
    cap={}
    for mask,v in q.items():
        if mask.bit_count()!=2 or not v:continue
        i=mask&-mask
        j=i^mask
        if v>0:
            load[i]+=v
            load[j]+=v
        else:cap[i,j]=cap[j,i]=-v
    while True:
        prev={i:0 for i,v in load.items() if v>0}
        fifo=list(prev)
        sink=0
        for i in fifo:
            if load[i]<0:
                sink=i
                break
            for j in load:
                if j not in prev and cap.get((i,j),0)>0:
                    prev[j]=i
                    fifo.append(j)
        if not sink:break
        quantity=-load[sink]
        path=[]
        while prev[sink]:
            i=prev[sink]
            path.append((i,sink))
            quantity=min(quantity,cap[i,sink])
            sink=i
        quantity=min(quantity,load[sink])
        need(quantity>0,'strict routing progress')
        load[sink]-=quantity
        load[path[0][1]]+=quantity
        for i,j in path:
            cap[i,j]-=quantity
            cap[j,i]+=quantity
    prices={a|b:z+q[a|b] for (a,b),z in cap.items() if a<b and z!=-q[a|b]}
    lower=sum(q.values())-2*sum(max(0,v)for v in load.values())
    choice=max(load,key=lambda i:(load[i],-i)) if load else 0
    return lower,choice,[[m,prices[m]]for m in sorted(prices)]


def propose(terms,walk):
    p,live,goal,scale=oriented(terms,walk)
    def visit(mask,negative):
        stop()
        q={}
        for m,v in p.items():
            k=m&~mask
            q[k]=q.get(k,0)+(-v if (m&negative).bit_count()%2 else v)
        low,pivot,route=offer(q,live^mask)
        if low>=goal:return ['A',route]
        if mask.bit_count()==LIMIT:return ['W']
        need(pivot and pivot&live and not (pivot&mask),'invalid minimizing claim')
        return [pivot,visit(mask|pivot,negative),visit(mask|pivot,negative|pivot)]
    return dict(method=METHOD,scale=scale,tree=visit(0,0))


def walsh(q,free):
    """Exact fallback at the depth cap. In-place Walsh-Hadamard transform."""
    d=free.bit_count()
    need(d<=LEAF_BITS,'transform size')
    tab=[0]*(1<<d)
    labels={v:1<<i for i,v in enumerate(bits(free))}
    for m,v in q.items():tab[sum(labels[b]for b in bits(m))]+=v
    step=1
    while step<len(tab):
        stop()
        for start in range(0,len(tab),2*step):
            for i in range(start,start+step):
                a,b=tab[i],tab[i+step]
                tab[i],tab[i+step]=a+b,a-b
        step*=2
    return min(tab)


def minorant(q,free,route):
    """For an edge i<j, choose its affine minorant independently."""
    need(type(route)is list and len(route)<=231,'price vector')
    previous=0
    prices={}
    for pair in route:
        need(type(pair)is list and len(pair)==2,'price pair')
        edge,r=pair
        need(type(edge)is int and previous<edge and edge.bit_count()==2 and
             not(edge&~free) and q.get(edge,0)<0 and type(r)is int and
             0<abs(r)<=-q[edge],'invalid affine price')
        previous=edge
        prices[edge]=r
    constant=q.get(0,0)
    linear={k:q.get(k,0)for k in bits(free)}
    for m,a in q.items():
        if m.bit_count()!=2:continue
        i,j=bits(m)
        constant-=abs(a)
        if a>0:
            # a x y >= a(x+y-1)
            linear[i]+=a
            linear[j]+=a
        else:
            # a x y >= a + r(x-y) whenever |r| <= -a
            r=prices.get(m,0)
            linear[i]+=r
            linear[j]-=r
    return constant-sum(map(abs,linear.values()))


def verify(terms,walk,certificate):
    p,live,goal,scale=oriented(terms,walk)
    need(type(certificate)is dict and set(certificate)=={'method','scale','tree'}
         and certificate['method']==METHOD and type(certificate['scale'])is int
         and certificate['scale']==scale,'proof header')
    report=dict(affine=0,walsh=0,walsh_points=0,prices=0,depth=0,covered=0,
                unique_proved=walk['ties']==1)
    def check(q,free,node,depth):
        stop()
        need(type(node)is list and node and depth<=LIMIT,'partition node')
        d=free.bit_count()
        report['depth']=max(report['depth'],depth)
        if node[0]=='A':
            need(len(node)==2,'affine leaf')
            lower=minorant(q,free,node[1])
            report['affine']+=1
            report['prices']+=len(node[1])
        elif node[0]=='W':
            need(len(node)==1 and depth==LIMIT,'transform leaf')
            lower=walsh(q,free)
            report['walsh']+=1
            report['walsh_points']+=1<<d
        else:
            k=node[0]
            need(len(node)==3 and depth<LIMIT and type(k)is int and k>0 and
                 k.bit_count()==1 and k&free,'invalid or repeated split')
            # Independent restriction by coefficient addition. Both signs
            # must succeed, including every nonminimizing sibling.
            for sign,child in ((1,node[1]),(-1,node[2])):
                local={m:c for m,c in q.items() if not (k&m)}
                for m,c in q.items():
                    if k&m:local[k^m]=local.get(k^m,0)+sign*c
                check(local,free^k,child,depth+1)
            return
        need(lower>=goal,'unproved subcube')
        report['covered']+=1<<d
    check(p,live,certificate['tree'],0)
    need(report['covered']==1<<live.bit_count(),'incomplete cover')
    return report


def check_case(row):
    walk=row['exhaustive']
    result=verify(row['coefficients'],walk,row['certificate223'])
    need(all(type(row[k])is int for k in ('reference_minimum','total_weight','divisor',
        'remainder','python_numerator','requested_numerator','surplus')),'integer normalization')
    den=row['total_weight']*F2
    need(row['reference_minimum']==walk['minimum'] and den==row['divisor'] and den>0,
         'different signed minimum or scale')
    n,r=divmod(walk['minimum']*Q,den)
    need((n,r)==(row['python_numerator'],row['remainder']) and
         n-row['requested_numerator']==row['surplus']>=0,'incorrect quotient')
    return result


def read(raw):
    def unique(items):
        d=dict(items)
        need(len(d)==len(items),'duplicate key')
        return d
    def not_number(val):raise ValueError('integer JSON only: '+val)
    return json.loads(raw,object_pairs_hook=unique,parse_float=not_number,parse_constant=not_number)


def summaries(doc):
    items=doc['checked_cases']
    need(doc['status']=='PASS' and set(items)=={'minimum on patch','minimum retained'}
         and type(doc['total_assignments'])is int,'two cases required')
    out={}
    for k,row in items.items():
        need(k==row['case'],'switched sample')
        report=check_case(row)
        need(json.dumps(report,sort_keys=True)==json.dumps(row['coverage223'],sort_keys=True),
             'inconsistent coverage report')
        out[k]=report
    need(sum(q['covered']for q in out.values())==doc['total_assignments'],'aggregate coverage')
    return out


def main():
    parser=argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    parser.add_argument('report',type=Path)
    args=parser.parse_args()
    source=args.report.resolve(strict=True)
    need(source.drive.upper()=='E:' and source.is_file() and source.stat().st_size<128<<20,
         'select a local sign222 JSON report')
    raw=source.read_bytes()
    report=summaries(read(raw))
    print(json.dumps(dict(status='PASS',scope='two integer polynomials only',
                         source=hashlib.sha256(raw).hexdigest(),cases=report),sort_keys=True))


if __name__=='__main__':main()
