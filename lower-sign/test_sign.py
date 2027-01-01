"""Read back the emitted Lean lists and split graph. This never invokes Lean or the price generator.

python -B -I -S -W error -X utf8 -u test_sign.py GENERATED_DIRECTORY
"""
from pathlib import Path
from hashlib import sha256
import json,re,sys
from copy import deepcopy
from itertools import product
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
from emit_sign import validate, audit

def need(test,msg):
    if not test:
        raise ValueError(msg)

def read_blocks(src,typ):
    ans={}
    for name,body in re.findall(r'(?ms)^def (\w+) : '+typ+r' := \[\n(.*?)\n\]',src):
        need(name not in ans,'duplicate block')
        lines=[]
        for line in body.splitlines():
            m=re.fullmatch(r'  \((-?\d+),(-?\d+)\),?',line)
            need(m,'pair text')
            lines.append([int(m[1]),int(m[2])])
        ans[name]=lines
    return ans

def check_leaf(terms,partial,prices):
    # Work in the original coordinates. Only genuinely free labels enter the slope sum.
    need(len(prices)==len(terms),'price count')
    slopes={}
    constant=0
    for (mask,c),(a,b) in zip(terms,prices):
        labels=[1<<i for i in range(28) if mask>>i&1]
        need(len(labels)<=2,'degree')
        labels+=[0]*(2-len(labels))
        residuals=[]
        for label,slope in zip(labels,[a,b]):
            if label not in partial:
                slopes[label]=slopes.get(label,0)+slope
            else:
                need(slope==0,'unexpected price on fixed variable')
        for x,y in product((-1,1),repeat=2):
            if partial.get(labels[0],x)==x and partial.get(labels[1],y)==y:
                residuals.append(c*x*y-a*x-b*y)
        constant+=min(residuals)
    return constant-sum(abs(v) for v in slopes.values())

def clause(records,case,rows,steps,fees,proofs):
    raw=records[case]
    need(rows==raw['coefficients'],'source')
    labels=set(1<<i for i in range(28) if any(mask>>i&1 for mask,_ in rows))
    arg=raw['argmin_negative_mask']
    value=sum(c*(-1)**((m&arg).bit_count()) for m,c in rows)
    need(value==raw['minimum'],'attainment')
    used_steps=set()
    used_leaves=set()
    bounds=[]
    def visit(node,partial):
        fees_name=node+'Fees'
        if fees_name in fees:
            need(node not in proofs and fees_name not in used_leaves,'leaf')
            used_leaves.add(fees_name)
            lower=check_leaf(rows,partial,fees[fees_name])
            need(lower>=value,'lower')
            bounds.append(lower-value)
            return 2**(len(labels)+1-len(partial))
        need(node in proofs,'missing proof')
        pivot=proofs[node]
        need(pivot in labels and pivot not in partial,'bad pivot')
        count=0
        for end,sign in [('L',1),('R',-1)]:
            child=node+end
            need(child in steps and steps[child]==(node,pivot,sign),'partition')
            used_steps.add(child)
            count+=visit(child,dict(partial)|{pivot:sign})
        return count
    count=visit(case+'Node',{0:1})
    need(used_steps=={k for k in steps if k.startswith(case)},'unused step')
    need(used_leaves=={k for k in fees if k.startswith(case)},'unused prices')
    need(count==1<<raw['dimension'] and min(bounds)==0,'cardinality or tightness')
    q=36028797018963968
    den=raw['total_weight']*(200*q*(1<<256))**2
    need(den>0 and den==raw['divisor'],'scale')
    n=raw['requested_numerator']+raw['surplus']
    need(raw['surplus']>=0 and n==raw['python_numerator'],'numerator')
    need(value*q-n*den==raw['remainder'] and 0<=raw['remainder']<den,'remainder')
    return (count,len(bounds),bounds.count(0),n)

def reject(log,desc,fn,*args):
    try:
        fn(*args)
    except ValueError:
        log.append(desc)
        return
    raise RuntimeError('did not reject '+desc)

def main(dest):
    raw=(ROOT/'two_cases.json').read_bytes()
    need(sha256(raw).hexdigest()=='d7d570d07d2e6f553a8029466702cd9a2d043d2b19c9dd25ce8dd3e7a272b9f7','digest')
    records=json.loads(raw)['cases']
    data=(dest/'SignData.lean').read_text('utf8')
    final=(dest/'SignMinima.lean').read_text('utf8')
    leaves='\n'.join(path.read_text('utf8') for path in sorted(dest.glob('SignPage*.lean')))
    terms=read_blocks(data,'Terms')
    fees=read_blocks(leaves,'Prices')
    steps={c:(p,int(k),-1 if b=='true' else 1) for c,p,k,b in re.findall(
        r'def (\w+) : Poly := (\w+)\.map \(freeze (\d+) (true|false)\)',data)}
    proofs={p:int(k) for p,k in re.findall(r'fork \(p := (\w+)\) (\d+) \1L_ok \1R_ok',final)}
    need((len(terms),len(steps),len(proofs),len(fees))==(2,50,25,27),'shape')
    refused=[]
    for name in ('patch','retained'):
        vals=terms[name+'Rows']
        print(name,'assignments, leaves, tight leaves, numerator',
              clause(records,name,vals,steps,fees,proofs))
        for key in ['minimum','requested_numerator','remainder','python_numerator',
                    'surplus','total_weight','dimension','argmin_negative_mask']:
            changed=deepcopy(records[name])
            changed[key]+=1
            reject(refused,name+' change '+key,validate,name,changed)
        reject(refused,name+' reverse rows',clause,records,name,vals[::-1],steps,fees,proofs)
        malformed=deepcopy(records[name])
        malformed['coefficients'][1][0]=7
        reject(refused,name+' degree',validate,name,malformed)
    vals=terms['patchRows']
    bad=steps.copy()
    bad['patchNodeL']=steps['patchNodeR']
    reject(refused,'repeat a half',clause,records,'patch',vals,bad,fees,proofs)
    bad=proofs.copy()
    bad['patchNode']=0
    reject(refused,'empty pivot',clause,records,'patch',vals,steps,fees,bad)
    vals=terms['retainedRows']
    bad=deepcopy(fees)
    bad['retainedNodeFees'].pop()
    reject(refused,'drop price',clause,records,'retained',vals,steps,bad,proofs)
    bad['retainedNodeFees']=[[0,0]]*len(vals)
    reject(refused,'broken certificate',clause,records,'retained',vals,steps,bad,proofs)
    report="#print axioms x\n"
    need(audit('m',report,"'m.x' depends on axioms: [Classical.choice, propext]")==1,'policy')
    for bad in ['sorryAx','CustomAx','Lean.ofReduceBool']:
        reject(refused,bad,audit,'m',report,"'m.x' depends on axioms: ["+bad+"]")
    reject(refused,'missing audit',audit,'m',report,'')
    print('REJECTED',len(refused),json.dumps(refused))
    print('SIGN READBACK PASS')

if __name__=='__main__':
    main(Path(sys.argv[1]).resolve())
