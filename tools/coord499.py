from decimal import Decimal as D,getcontext
from math import atan2,degrees
import json
from pathlib import Path
getcontext().prec=90
root=Path(__file__).resolve().parents[1]
poly=json.loads((root/'data/polygon.json').read_text('utf8'))
vertices=[(D(x)/10**12,D(y)/10**12) for x,y in poly['vertices']]
H=D('.5')
a,b0,c0,t,eps=(D(x) for x in ['.1253112450849061','.0368374080560408','.1256921801227605','.0494449018078645','.000279759'])
r=D(3).sqrt()/2
def plus(x,y):return x[0]+y[0],x[1]+y[1]
def sub(x,y):return x[0]-y[0],x[1]-y[1]
def neg(x):return -x[0],-x[1]
def dot(x,y):return x[0]*y[0]+x[1]*y[1]
def norm(x):return dot(x,x).sqrt()
def sc(a,x):return a*x[0],a*x[1]
def unit(x):return sc(1/norm(x),x)
def J(x):return -x[1],x[0]
def det(x,y):return dot(J(x),y)
def arg(x):return degrees(atan2(float(x[1]),float(x[0])))%360
def meet(m,l):
    h=sub(l,m)
    return plus(sc(H,plus(m,l)),sc((1/dot(h,h)-H*H).sqrt(),J(h)))
def tang(e,x):
    z=sub(x,e)
    return plus(e,sc(1/dot(z,z),sub(z,sc((dot(z,z)-1).sqrt(),J(z)))))
def ba(x):return dot(j,x)-(1-(dot(v,x)+H)**2).sqrt()
def ch(x):return dot(k,x)-(1-(dot(w,x)+H)**2).sqrt()
def M(d):return -H,d
def N(b):return plus(sc(-H,v),sc(b,j))
def L(c):return plus(sc(-H,w),sc(c,k))
def d(c):return L(c)[1]+(1-(L(c)[0]+H)**2).sqrt()
def plane(x,y):
    normal=neg(J(sub(y,x)))
    return normal,dot(normal,x)
def X(b,c):return meet(N(b),L(c))
def cmul(z,x):return plus(sc(z[0],x),sc(z[1],J(x)))
def ha(t):return (1-t*t)/(1+t*t), 2*t/(1+t*t)
u,v,w=(D(1),D(0)),(H,r),(-H,r)
j,k=J(v),neg(J(w))
p,q=ha(-2*a),cmul(v,ha(-2*a))
A=cmul(w,(q[0],-q[1]))
e,f=(-r,-H),(-r,H)
d0,da=d(c0),d(a)
I,R,U=X(a,a),X(b0,c0),X(-b0,d0)
Q,G=L(a),L(da)
T=tang(Q,R)
bt=ba(T)
V=X(-bt,da)
Z,Zb=(H,-a),neg(N(a))
Rz=sc(H/dot(neg(p),f),f)
s0=(1-(H-Rz[0])**2).sqrt()-Rz[1]
Zs=(H,-s0)
m=H-eps-dot(e,Z)
Ue=plus(Z,sub(sc(m,e),sc((1-m*m).sqrt(),J(e))))
Te=meet(Zs,Zb)
ntr,htr=plane(T,R)
nru,hru=plane(R,U)
nll,hll=plane(Ue,Te)
edges=[plane(x,y) for x,y in zip(vertices,vertices[1:]+vertices[:1])]
if __name__=='__main__':
    for x in ['bt','d0','da','s0','T','R','U','V','Ue','Te','A','I','ntr','htr','nru','hru']:
        print(x,globals()[x])
    for h in [sub(I,N(a)),sub(R,N(b0)),sub(R,L(c0)),sub(U,N(-b0)),sub(U,L(d0)),sub(T,N(bt)),sub(T,Q),ntr,nru,sub(V,N(-bt)),sub(V,G),A]:
        print(round(arg(h),8),float(dot(j,h)),float(dot(k,h)))
    for i,(n,o) in enumerate(edges):
        if i%30==0 or (107<arg(n)<118) or abs(arg(n)-arg(nll))<1 or norm(n)>D('.003'):
            print('%3d %11.7f %.9g %.11f %.11f'%(i,arg(n),norm(n),*vertices[i]))
