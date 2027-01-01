"""Cross-check the price records, the two final tables and the 22 integer tests.
Uses no modules from the proof scripts. Inputs are the Upper255 directory and
the folder containing the generated UpperCompactPart000/UpperDensePart026 files.
"""
from pathlib import Path
from math import isqrt
import json,re,sys
from hashlib import sha256

HERE=Path(__file__).resolve().parent
D=10**30
K=10**26
R=isqrt(3*D*D//4)
AL=125310885334202342200325408937
XL=3*D//4+R*AL//D
DH=(AL+1-R+1)//2+isqrt(D*D-XL*XL)+1

def need(ok,tag):
    if not ok:
        raise ValueError(tag)

def grid(i,z,abc,t):
    x=i*D//2000
    A,B,C=(a*2*D*(D//K) for a in abc)
    need(0<=t and t*t+x*x<=D*D<=(t+1)**2+x*x,'root')
    a=-(t+1)*D+2*R*x-A
    b=2*R*t+x*D-B
    h=2*D*D-t*D+2*x*(DH-z*D//10**8)
    u=-t*D+2*(R+1)*x
    v=2*(R+1)*(t+1)+x*D
    c=A+B+C-h-u-v
    for val,tag in zip((a,b,c),('X','Y','offset'),strict=True):
        need(val>=0,tag)
    return a,b,c

def det(u,v): return u[0]*v[1]-u[1]*v[0]

def verify(root,parts):
    src=(HERE/'UpperPlacement.lean').read_text(encoding='utf-8')
    raw=(HERE/'UpperGArithmetic.lean').read_text(encoding='utf-8')
    anchors=(HERE/'UpperAnchors.lean').read_text(encoding='utf-8')
    cert=(root/'contact214'/'proof218.json').read_bytes()
    need(sha256(cert).hexdigest()=='462121fa089f27205416f44b57d169b9a3dca0c11279a9f50b715b04e85097f2','price pin')
    rows=json.loads(cert)['first_rows']
    prices=json.loads(re.search(r'def prices : List ℕ :=\s*(\[[0-9,\s]+\])',src).group(1))
    need(prices==[rows[str(j)][0] for j in range(179,201)],'prices')
    data=[(list(map(int,z.split(','))),int(t)) for z,t in re.findall(r'\(⟨([-0-9,]+)⟩,([0-9]+)\)',raw)]
    need(len(data)==22,'length')
    long_rows=[list(map(int,x.split(','))) for x in re.findall(r'def (?:old|new)I : UpperArea.Line :=\s*⟨([-0-9,]+)⟩',anchors)]
    need(len(long_rows)==2,'endpoints')
    need(str(DH) in raw and str(R) in raw and str(R+1) in raw,'constants')
    out={}
    for tag,block,file,audit in [('compact','compactPart000B09','joined218','audit218'),('dense','densePart026B07','dense218','auditDense218')]:
        doc=json.loads((root/'terra213'/(file+'.json')).read_text())
        cols=json.loads((root/'terra213'/(audit+'.json')).read_text())['wide']['rows']
        need(cols==[[i,*rows[str(i)]] for i in range(179,201)],'price records')
        lines=doc['lines']
        target=[(i,x,p*2000//d) for i,(x,k,p,d) in enumerate(lines) if k=='g218']
        need([j for _,_,j in target]==list(range(199,178,-1)),'indices')
        need([x for _,x,_ in target][::-1]==[x for x,_ in data[:-1]],'retained values')
        need(data[-1][0] not in [x for x,_,_,_ in lines],'excluded endpoint')
        path=parts/('Upper'+block[0].upper()+block[1:].split('B')[0]+'.lean')
        text=path.read_text(encoding='utf-8').split('def '+block+' : List Line :=')[1].split(']')[0]
        for x in long_rows+[r for r,_ in data[:-1]]:
            need('⟨'+','.join(map(str,x))+'⟩' in text,'source block')
        out[tag]=dict(rows=len(lines),retained=len(target),first_0based=target[0][0],last_0based=target[-1][0],block=block)
    margins=[grid(i,prices[i-179],x,t) for i,(x,t) in enumerate(data,179)]
    out['minimum']=[min((m[k],i+179) for i,m in enumerate(margins)) for k in range(3)]
    out['unit']=2*D*(D//K)
    q=data[-2][0]
    u=data[-1][0]
    v=long_rows[-1]
    a,b,d=det(v,u),det(u,q),det(v,q)
    excess=d*u[2]-a*q[2]-b*v[2]
    need(min(a,b,d,excess)>0,'strict redundancy')
    out['redundancy']=[excess,d*K]
    rejects=[]
    for k,tag in enumerate(('X','Y','offset','root')):
        x,t=data[0]
        x=list(x)
        if k<2: x[k]+=1
        elif k==2: x[2]-=1
        else: t+=1
        try: grid(179,prices[0],x,t)
        except ValueError as e:
            need(str(e)==tag,'wrong rejection')
            rejects.append(tag)
        else: raise ValueError('accepted '+tag)
    return dict(status='PASS',verified=22,controls=rejects,**out)

if __name__=='__main__':
    print(json.dumps(verify(Path(sys.argv[1]),Path(sys.argv[2])),indent=2))
