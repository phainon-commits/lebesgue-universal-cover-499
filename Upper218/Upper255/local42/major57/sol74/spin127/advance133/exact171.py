"""Interval contraction for the simultaneous three-event endpoint.
No approximate arithmetic or nonlinear solver is used by this verifier.
"""
import json
import sys
from pathlib import Path

sys.path.insert(0,str(Path(__file__).resolve().parents[5]/'poly58'))
from chord152 import (I,iv,span,A,H,O,r,j,k,W,F,D,J,dot,det,add,sub,mul,
                      base,mag,lt,meet,check)

CENTER=('0.000294675103739018489922982450',
        '0.000025929680750478264700855650',
        '0.000276338238720363786920200219')
RAD=iv('1e-23')
GT=span('.052865428334900335','.052865428334900338')
B=(('0.0887841','0.2712669','0.1734351'),
   ('-0.0090789','0.9968788','0.6373567'),
   ('-0.0164779','0.0117658','6.7903844'))
R=range(3)


class Jet:
    def __init__(self,v,d=(O,O,O)):
        self.v=iv(v)
        self.d=d

    @staticmethod
    def val(x):
        return x if type(x) is Jet else Jet(x)

    def __add__(self,b):
        b=Jet.val(b)
        return Jet(self.v+b.v,tuple(x+y for x,y in zip(self.d,b.d)))

    __radd__=__add__

    def __neg__(self):
        return Jet(-self.v,tuple(-v for v in self.d))

    def __sub__(self,b):
        return self+(-Jet.val(b))

    def __rsub__(self,b):
        return Jet.val(b)+(-self)

    def __mul__(self,b):
        b=Jet.val(b)
        return Jet(self.v*b.v,tuple(x*b.v+self.v*y for x,y in zip(self.d,b.d)))

    __rmul__=__mul__

    def __truediv__(self,b):
        b=Jet.val(b)
        q=self.v/b.v
        return Jet(q,tuple((x-q*y)/b.v for x,y in zip(self.d,b.d)))

    def __rtruediv__(self,b):
        return Jet.val(b)/self

    def root(self):
        q=self.v.root()
        lt(0,q,'smooth square root')
        return Jet(q,tuple(x/(2*q) for x in self.d))


def vec(x):
    return tuple(map(Jet,x))


def left(x,y):
    d=sub(y,x)
    return add(mul(Jet(H),add(x,y)),mul((1/dot(d,d)-Jet(H)/2).root(),J(d)))


def evaluate(box):
    # Only Te, Z, N0, q and n are needed from E-independent geometry.
    b=base(iv(A),iv('.000294'),iv('.0529'))
    Z,Te,n,q=[vec(b[tag]) for tag in ('Z','Te','n','q')]
    e0,f,w,jj,kk=[vec(u) for u in (D,F,W,j,k)]
    rr,a,half=Jet(r),Jet(A),Jet(H)
    E,h,z=(Jet(box[i],tuple(iv(int(i==m)) for m in R)) for i in R)
    m=half-E-dot(e0,Z)
    U=add(Z,sub(mul(m,e0),mul((1-m*m).root(),J(e0))))
    Delta=mul(2*E/(E+dot(e0,Te)-half),sub(Te,U))
    p=dot(J(e0),Delta)
    kap=p*p/(4*E)
    Bc=2*(1-E)/(1-2*E+(1+4*kap*(1-E)).root())
    X=add(U,mul(Bc,Delta))
    u=half-X[0]
    d1=X[1]+(1-u*u).root()
    N=add(vec((-H/2,-r/2)),mul(d1,jj))
    P=left(U,N)
    sig=half+h-dot(n,N)
    Q=dot(J(n),N)-(1-sig*sig).root()
    Y=add(mul(half+h,n),mul(Q,J(n)))
    v=half+dot(w,Y)
    c=dot(kk,Y)-(1-v*v).root()
    eps=Jet('.0001')/(a+rr/3)
    t=eps/(2*rr)
    B0=sub(mul(-1,e0),mul(-eps,J(e0)))
    A0=vec((0,1))
    def coeff(prod):
        return prod(B0,P)-(1-t)*prod(A0,Y)+(1+t)*prod(f,Z)
    x,y=coeff(dot),coeff(det)
    rad=(x*x+y*y).root()
    pi=half-eps*rr/3-rad
    g=-y/(rad-x)
    C,S=(1-z*z)/(1+z*z),2*z/(1+z*z)
    Uq,Dq=q[0]+q[1]/(2*rr),q[1]/rr
    eq=h*C-(Q+Uq*c+Dq*a)*S-(1+Uq-Dq)*(1-C)/2
    tilt=((1+eps*eps).root()-1-eps*(d1+rr/3)
          +(-a-d1-c+eps*(half+(c-a)/(2*rr)))*S
          +(half+eps*(d1+1/(2*rr)))*(1-C))
    aux=dict(D1=d1,Q=Q,c=c,C0=x,D0=y,gt=g,Yx=Y[0],Yy=Y[1])
    return (pi,eq,tilt),{key:value.v for key,value in aux.items()}

def enclosure(center=CENTER,radius=RAD):
    return tuple(span(iv(c)-radius,iv(c)+radius) for c in center)


def verify(center=CENTER,radius=RAD,pre=B,gt=GT):
    lt(0,radius,'radius')
    check(len(center)==3,'dimension')
    check(len(pre)==3 and all(len(row)==3 for row in pre),'matrix')
    box=enclosure(center,radius)
    F0,_=evaluate(tuple(map(iv,center)))
    F,aux=evaluate(box)
    eye=tuple(tuple(iv(int(i==j)) for j in R) for i in R)
    def row(i,v):
        return sum(iv(pre[i][k])*v[k] for k in R)
    for i in R:
        off=mag(row(i,[p.v for p in F0]))
        dev=[eye[i][m]-row(i,[p.d[m] for p in F]) for m in R]
        norm=sum(map(mag,dev))
        lt(norm,'.00001','contraction')
        lt(off,'1e-25','center')
        lt(off+norm*radius,radius,'inside')
        aux['row '+str(i)]=norm
        aux['offset '+str(i)]=off
    for key in ['C0','D0']:
        lt(aux[key],0,'angle coefficient')
    lt(I(gt.l,gt.l),aux['gt'],'gamma lower')
    lt(aux['gt'],I(gt.h,gt.h),'gamma upper')
    for i,key in enumerate(('E','H','z')):
        aux[key]=box[i]
    return dict(values={k:v.rep() for k,v in aux.items()},
                center_residual=[p.v.rep() for p in F0],
                jacobian=[[x.rep() for x in p.d] for p in F])


def main():
    full=verify()
    bad=[]
    for label,fn in [
        ('radius',lambda:verify(radius=O)),
        ('dimension',lambda:verify(center=CENTER[:2])),
        ('matrix',lambda:verify(pre=B[:2])),
        ('contraction',lambda:verify(pre=((0,0,0),)*3)),
        ('center',lambda:verify(center=(iv(CENTER[0])+iv('1e-20'),*CENTER[1:]))),
        ('inside',lambda:verify(radius=iv('1e-33'))),
        ('gamma lower',lambda:verify(gt=span('.053','.054'))),
        ('gamma upper',lambda:verify(gt=-GT)),
    ]:
        try:
            fn()
        except ValueError as ex:
            if str(ex)!=label:
                raise ValueError('wrong refusal '+label+' got '+str(ex)) from None
            bad.append(label)
        else:
            raise ValueError('missed refusal '+label)
    return dict(status='PASS',a=A,center=CENTER,radius=RAD.rep(),pre=B,
                fields=len(full['values']),full=full,rejected=bad)


if __name__=='__main__':
    print(json.dumps(main(),sort_keys=True))
