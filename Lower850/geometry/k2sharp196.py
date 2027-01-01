"""Sharp uniform quadratic separation in the K2 angular step at r=1441/20000.
Optional strengthening, independent of the numerical approximation to M.
Run python -B -I -S -X utf8 -W error k2sharp196.py.
See k2sharp196.zh.md for the sign branches and the optimality limit.
"""
from pathlib import Path
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parent))
from k2exact195 import F,R,X,ROOT,P,poly,need,table,data,square_identity,floor3


def restrict(p,l,h):
    need(type(l)in(int,F) and type(h)in(int,F) and 0<=l<h<=1,'segment')
    t=l+(h-l)*X
    out=poly(0)
    for pair in reversed(p.c):
        out=out*t+P([pair])
    return out


def parts(delta=F(0)):
    r,a,b,u,D,B,C,L,Pm,Pp,Sm,Sp=data(R)
    x=X
    need((a-r-F(1,2)).positive() and b.positive() and u.positive(),'radicand domain')
    need(Sm-D*((a-r)*(a-r)-F(1,4))==3*a*r*(1-x)*(1-x) and Sp-Sm==12*a*r*x,
         'positive radicands')
    need(D==3+x*x and C==(1-x)*(3+x) and B==3+x*(2-x),'signs')
    need(Sm.coeff(0)==(3*b*b).coeff(0) and L.coeff(0)==(-3*b).coeff(0),'limits')
    square_identity(D,B,C,L,Pp,Sp)
    inverse=(F(1,2)+r*ROOT)/(F(1,4)-3*r*r)
    need(u*inverse==1,'inverse')
    c=r*r*(2+3*inverse)*(2+3*inverse)/2+delta
    T=2*Pm-c*x*D
    U=x*T*T-4*C*Pp*Sm
    # V=2*T*L*sqrt(D*Sm), Q=(U^2-V^2)/x^2.
    V2=4*T*T*L*L*D*Sm
    need(x*U==x*x*T*T+L*L*D*Sm-B*B*Sm*Sp,'rational part')
    Q=(U*U-V2).divide_x().divide_x()
    need(x*x*Q==U*U-V2,'double zero')
    need(P([U.coeff(0)])==-108*(b*b+F(1,4))*b*b,'nonzero at origin')
    return c,T,L,U,Q


def margins(T,L,U,Q,l=F(1,3),h=F(17,50)):
    need(0<l<h<1,'segment order')
    vectors={}
    for name,raw,d,i,j in (
        ('T',T,3,0,1),('minus_L',-L,2,0,h),('U',U,7,l,1),
        ('minus_Q',-Q,12,0,l),('Q',Q,12,h,1)):
        need(len(raw.c)==d+1,'degree')
        v=table(restrict(raw,i,j),d,1000)
        need(min(v)>0,'positive floor')
        vectors[name]=v
    return vectors


def verify():
    c,T,L,U,Q=parts()
    saved=margins(T,L,U,Q)
    expected={'T':1005,'minus_L':19,'U':31,'minus_Q':8,'Q':18}
    need({k:min(v)for k,v in saved.items()}==expected,'normalized minima')
    n=floor3(c.c[0],10**80)
    need((c-F(n,10**80)).positive() and (F(n+1,10**80)-c).positive(),'strict enclosure')
    fail='nonpositive Bernstein coefficient'
    cases=[
        ('raise_constant',lambda:parts(F(1,10**30)),'exact x factor'),
        ('lower_constant',lambda:parts(-F(1,10**30)),'exact x factor'),
        ('early_middle',lambda:margins(T,L,U,Q,l=F(3,10)),fail),
        ('late_middle',lambda:margins(T,L,U,Q,h=F(7,20)),fail),
        ('wrong_Q',lambda:margins(T,L,U,-Q),fail),
        ('wrong_T',lambda:margins(-T,L,U,Q),fail),
        ('gap',lambda:margins(T,L,U,Q,l=F(7,20)),'segment order'),
        ('outside',lambda:restrict(T,0,F(6,5)),'segment')]
    refused=[]
    for label,trial,want in cases:
        try:
            trial()
        except ValueError as e:
            need(str(e)==want,'wrong rejection '+label)
            refused.append(label)
        else:
            raise ValueError('unrejected '+label)
    return dict(status='PASS',r=str(R),c='r^2*(2+3/u)^2/2',
              c_strict=['0.'+str(z).zfill(80)for z in (n,n+1)],
              thresholds=['1/3','17/50'],floor_1000=saved,rejected=refused)


if __name__=='__main__':
    print(json.dumps(verify(),sort_keys=True,separators=(',',':')))
