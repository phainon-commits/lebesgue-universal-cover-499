"""Seven-point necessary test on every corrected right normal in the witness range."""
from pathlib import Path
from hashlib import sha256
import json,sys
H=Path(__file__).resolve().parent
sys.path.insert(0,str(H.parent/'uw28/right74/right90'))
from seven_cut import E,a,r,f,v,j,u,lin,dot,K0,ROWS,certify,require,p,q,w
STEPS={186:255,187:240,188:270}
def audit(idx,n,bad=False):
    row=next(x for x in ROWS if x[0]==n)
    cert=certify(*row)
    cap=E(row[6])
    e=E(n)/10**6
    eps=e/(a+r/3)
    fn=H/('compact%d.json'%idx)
    data=fn.read_bytes()
    doc=json.loads(data)
    require(len(doc['lines'])==499,"count")
    eta=E("1e-18")
    rows={label:(lin(E(1)/K0,(x,y),0,u),E(t)/K0)
          for ((x,y,t),label,_,_) in doc['lines']}
    for name,source in (("+u",u),("-u",(-u[0],-u[1])),("+w",w),("-w",(-w[0],-w[1])),
                        ("+v",v),("C",p),("E",(-q[0],-q[1])),("tilt",lin(-1,v,-eps,j))):
        x,target=rows[name]
        dx=lin(1,x,-1,source)
        require(dot(dx,dx)<eta*eta and target<f+eta+(eps*r/3 if name=='tilt' else E(0)),"row")
    metrics=[]
    total=0
    for i,((x,y,t),tag,num,den) in enumerate(doc["lines"]):
        if tag not in ("right","join"):continue
        total+=1
        m=(E(x)/K0,E(y)/K0)
        c,s=dot(m,v),dot(m,j)
        require(E('.98')<c and E('-1e-17')<s,"normal")
        if s<eps*c or E('.156')*c<s:continue
        U=e*(c+cap*(s-eps*c))
        h=E(t)/K0-dot(m,lin(-f,v,a,j))+U+E("3e-13")
        require(E(0)<h,"threshold")
        gap=h*h-dot(m,m)
        metrics.append((gap,i,s/c))
    require(len(metrics)>100 and any(E('.149')<x and x<E('.151') for _,_,x in metrics),"scope")
    fail=sum(g<E(0) for g,_,_ in metrics)
    gap,i,arg=min(metrics)
    require((bad and gap<E('-3.8e-8')) or (not bad and fail==0 and E(0)<gap),"seven points")
    return dict(table=fn.name,sha256=sha256(data).hexdigest(),step=n,applicable=len(metrics),
                outside=total-len(metrics),conflicts=fail,min_slack=gap.down(),row=i,ratio=arg.down())

if __name__=='__main__':
    require(len(sys.argv)==1,"args")
    print(json.dumps(dict(status='PASS',scale=10**18,
                     necessary=[audit(i,n) for i,n in STEPS.items()]),sort_keys=True))
