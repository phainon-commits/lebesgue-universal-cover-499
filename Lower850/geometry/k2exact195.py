"""Exact sample-free K2 angular and radial checks.
  python -B -I -S -X utf8 -W error k2exact195.py

Pairs (u,v) represent u+v*sqrt(3), with rational coefficients.
Table entries are floors of 100 times normalized Bernstein coefficients.
No floating point, trigonometric library, files, or geometry modules.
"""
from fractions import Fraction as F
from math import comb,isqrt
import json

R=F(1441,20000)
EXPECTED={'F1':[7,4,4,1],'F2':[11,10,6,3],
          'G1_4':[6,16,25,35,50,74,123],'G1_10':[32,29,27,26,24,25,35]}
ZERO=(F(0),F(0))


def need(ok,issue):
    if not ok:
        raise ValueError(issue)


def rational(n):
    need(type(n)in(F,int),'not a rational')
    return F(n)


def plus(z,w):
    return z[0]+w[0],z[1]+w[1]


def times(z,w):
    a,b=z
    c,d=w
    return a*c+3*b*d,a*d+b*c


def scale(z,t):
    return z[0]*t,z[1]*t


def sign(z):
    u,v=z
    if not v:
        return (u>0)-(u<0)
    if not u or (u>0)==(v>0):
        return 1 if v>0 else -1
    d=u*u-3*v*v
    need(d!=0,'rational sqrt(3)')
    return 1 if (u>0)==(d>0) else -1


def floor3(z,factor):
    """Exact floor even when the irrational coefficient is negative."""
    need(type(factor)is int and factor>0,'scale')
    u,v=scale(z,factor)
    den=u.denominator*v.denominator
    n=u.numerator*v.denominator
    k=v.numerator*u.denominator
    s=isqrt(3*k*k)
    if k<0:
        s=-s-1
    result=(n+s)//den
    need(sign((u-result,v))>=0 and sign((u-result-1,v))<0,'field floor')
    return result


class P:
    def __init__(self,rows):
        z=[(rational(u),rational(v))for u,v in rows]
        while z and z[-1]==ZERO:
            z.pop()
        self.c=tuple(z)

    def coeff(self,n):
        return self.c[n] if n<len(self.c) else ZERO

    def __eq__(self,other):
        return self.c==poly(other).c

    def __neg__(self):
        return P(scale(z,-1)for z in self.c)

    def __add__(self,other):
        other=poly(other)
        n=max(len(self.c),len(other.c))
        return P(plus(self.coeff(i),other.coeff(i))for i in range(n))

    __radd__=__add__

    def __sub__(self,other):
        return self+(-poly(other))

    def __rsub__(self,other):
        return poly(other)+(-self)

    def __mul__(self,other):
        other=poly(other)
        out=[ZERO]*(len(self.c)+len(other.c))
        for i,z in enumerate(self.c):
            for j,w in enumerate(other.c):
                out[i+j]=plus(out[i+j],times(z,w))
        return P(out)

    __rmul__=__mul__

    def __truediv__(self,t):
        return self*(1/rational(t))

    def divide_x(self):
        need(len(self.c)>=2 and self.c[0]==ZERO,'exact x factor')
        return P(self.c[1:])

    def positive(self):
        return len(self.c)==1 and sign(self.c[0])==1


def poly(n):
    return n if type(n)is P else P([(rational(n),0)])


X=P([(0,0),(1,0)])
ROOT=P([(0,1)])


def bernstein(p,n):
    """Standard binom(n,i)*x^i*(1-x)^(n-i) basis. Verify the inverse too."""
    need(type(n)is int and 0<=n<=32 and len(p.c)<=n+1,'degree bound')
    out=[]
    for i in range(n+1):
        z=ZERO
        for j in range(i+1):
            z=plus(z,scale(p.coeff(j),F(comb(i,j),comb(n,j))))
        out.append(z)
    for j in range(n+1):
        z=ZERO
        for i in range(j+1):
            z=plus(z,scale(out[i],(-1)**(j-i)*comb(n,i)*comb(n-i,j-i)))
        need(z==p.coeff(j),'Bernstein reconstruction')
    return out


def table(p,n,factor):
    values=bernstein(p,n)
    need(all(sign(z)==1 for z in values),'nonpositive Bernstein coefficient')
    return [floor3(z,factor)for z in values]


def data(radius):
    r=rational(radius)
    a=ROOT/3
    b=a/2-r
    u=b*ROOT
    x=X
    D=3+x*x
    B=3+2*x-x*x
    C=3-2*x-x*x
    L=r*D+a*(x*x+6*x-3)/2
    # Capital P and S include the denominator D.
    Pm=(a*a+r*r)*D+a*r*(x*x-6*x-3)
    Pp=(a*a+r*r)*D+a*r*(x*x+6*x-3)
    Sm=Pm-D/4
    Sp=Pp-D/4
    return r,a,b,u,D,B,C,L,Pm,Pp,Sm,Sp


def square_identity(D,B,C,L,Pp,Sp):
    need(B*B*Sp-D*L*L==4*X*C*Pp,'square identity')


def angular(radius=R,low=F(1,4),high=F(1,10)):
    r,a,b,u,D,B,C,L,Pm,Pp,Sm,Sp=data(radius)
    x=X
    low,high=rational(low),rational(high)
    need(0<r and (a-r-F(1,2)).positive() and (b-high).positive(),'radius or upper line')
    need(3*a*a==1 and L+3*b==x*(3*a+x*(r+a/2)),'normalization')
    need(C==(1-x)*(3+x) and B==3+x*(2-x),'angular signs')
    need(Sm-D*b*b==2*a*r*x*(x-3) and Sp-Sm==12*a*r*x,'radicands')
    need(Sm-D*((a-r)*(a-r)-F(1,4))==3*a*r*(1-x)*(1-x),'uniform radicand')
    square_identity(D,B,C,L,Pp,Sp)
    v,w=b-low*x,b-high*x
    # H0 = D^2 H. In (2xp_- - L sqrt(s_-))^2 - B^2 s_- s_+
    # the part independent of sqrt(s_-) equals 4xH.
    H0=x*Pm*Pm-C*Pp*Sm
    need(4*x*x*Pm*Pm+L*L*Sm*D-B*B*Sm*Sp==4*x*H0,'squared difference')
    rows={'F1':Sm-D*v*v,'F2':D*w*w-Sm,'G1_4':H0-D*Pm*L*v,'G1_10':H0-D*Pm*L*w}
    result={}
    for key,raw in rows.items():
        deg=3 if key[0]=='F' else 6
        g=raw.divide_x()
        need(x*g==raw and len(g.c)==deg+1,'deflated degree')
        result[key]=table(g,deg,100)
    return result


def direct(radius,weight=2):
    # Polynomial identity after multiplication by (uD)^2.
    r,a,b,u,D,B,C,L,Pm,Pp,Sm,Sp=data(radius)
    x=X
    g=u*D
    v=9-x*x
    Tm=b*g+r*x*(x-3)
    Tp=b*g+r*x*(x+3)
    need(a*u==b and B-D==2*x*(1-x) and v-2*D==3*(1-x)*(1+x),'cone')
    for T,S,k in ((Tm,Sm,-3),(Tp,Sp,3)):
        need(2*b*T==u*(S+D*b*b),'supporting line')
        h=r*x*(x+k)
        need(T*T-u*g*S==h*h,'tangent remainder')
    lhs=2*x*Pm*u*g-Tm*(B*Tp+L*g)
    rhs=r*r*x*x*(2*g*g+weight*v*g+v*B)
    need(lhs==rhs,'positive identity')
    return len(lhs.c)-1


def uniform_gap():
    # For 0<x<=1, B>=D, (9-x^2)>=2D. The positive identity gives a
    # strict lower bound 2*r^2*(1+1/u)^2 x^2 for the original gap.
    u=poly(F(1,2))-R*ROOT
    need(u.positive() and (2*R*R*(1+u)*(1+u)-F(139,1000)*u*u).positive(),
         'gap threshold')
    # The cleared angular identity is of degree <=4 in r:
    # Pm has degree 2, u has degree 1, Tm, Tp and L*g have degree 2.
    # Five exact specializations therefore also certify symbolic r.
    nodes=(R,F(0),F(1,8),F(1,4),F(1,2))
    need(len(set(nodes))==5,'distinct radii')
    degrees=[direct(t)for t in nodes]
    return dict(degree_x=max(degrees),r_nodes=[str(t)for t in nodes],
                lower_coefficient='139/1000')


def atan_box(t,terms=85):
    """Two consecutive exact partial sums, starting with the upper sum."""
    t=rational(t)
    need(0<t<=F(1,5) and type(terms)is int and 1<=terms<=151 and terms%2==1,'atan inputs')
    z=t*t
    # Horner evaluation of 1-z/3+...+z^(terms-1)/(2*terms-1).
    v=F(0)
    for j in range(terms-1,-1,-1):
        v=F(1,2*j+1)-z*v
    upper=t*v
    return upper-t*z**terms/(2*terms+1),upper


def machin(y=F(1,239)):
    x=F(1,5)
    y=rational(y)
    d=2*x/(1-x*x)
    # 0 < 4 atan x - atan y < pi/2, since 2 atan x < pi/4.
    need(0<y<x<1 and 0<d<1,'Machin quadrant')
    q=2*d/(1-d*d)
    need(q-y==1+q*y,'Machin tangent')
    a,b=atan_box(x)
    c,e=atan_box(y)
    return 16*a-4*e,16*b-4*c


def area(radius=R,terms=85):
    r=rational(radius)
    unit=10**115
    m=isqrt(3*unit*unit)
    need(m*m<3*unit*unit<(m+1)*(m+1),'sqrt(3) bracket')
    l,h=F(m,unit),F(m+1,unit)
    pl,ph=machin()
    need(3<pl<ph<4 and 0<6*r<l and h*r<2,'M range')
    # The arctan input increases with sqrt(3) and its denominator stays positive.
    lower=pl/8+l/4+2*atan_box(3*r/(2-l*r),terms)[0]-3*r
    upper=ph/8+h/4+2*atan_box(3*r/(2-h*r),terms)[1]-3*r
    need(F('.839083545912340')<lower<upper<F('.839083545912341'),'target bracket')
    grid=10**100
    n=(lower*grid)//1
    need(0<n<n+1<grid and n<lower*grid<upper*grid<n+1,'area grid')
    return ['0.'+str(z).zfill(100) for z in (n,n+1)]


def reference(rows):
    need(json.dumps(rows,sort_keys=True)==json.dumps(EXPECTED,sort_keys=True),'table drift')


def negatives(rows):
    *_,D,B,C,L,Pm,Pp,Sm,Sp=data(R)
    bad=dict(rows,F1=[7,4,4,2])
    tests=[
        ('constant',lambda:(1+X).divide_x(),'exact x factor'),
        ('degree',lambda:bernstein(X*X,1),'degree bound'),
        ('zero',lambda:table(X,1,100),'nonpositive Bernstein coefficient'),
        ('mixed',lambda:table(1-2*X,1,100),'nonpositive Bernstein coefficient'),
        ('type',lambda:poly(True),'not a rational'),
        ('sign',lambda:square_identity(D,B,C,L,Pp,Sm),'square identity'),
        ('slope',lambda:angular(low=F(1,10)),'nonpositive Bernstein coefficient'),
        ('radius',lambda:angular(F(2,25)),'radius or upper line'),
        ('weight',lambda:direct(R,1),'positive identity'),
        ('table',lambda:reference(bad),'table drift'),
        ('quadrant',lambda:machin(F(1,4)),'Machin quadrant'),
        ('denominator',lambda:machin(F(1,238)),'Machin tangent'),
        ('parity',lambda:atan_box(F(1,10),84),'atan inputs'),
        ('range',lambda:atan_box(F(1,4)),'atan inputs'),
        ('few terms',lambda:area(terms=1),'target bracket'),
        ('changed radius',lambda:area(R+F(1,100000)),'target bracket')]
    rejected=[]
    for label,test,want in tests:
        try:
            test()
        except ValueError as err:
            need(str(err)==want,'unexpected rejection '+label)
            rejected.append(label)
        else:
            raise ValueError('accepted '+label)
    return rejected


def verify():
    rows=angular()
    reference(rows)
    return dict(status='PASS',r=str(R),basis='normalized Bernstein [0,1]',
                floor_100=rows,positive=uniform_gap(),M_strict=area(),
                rejected=negatives(rows))


if __name__=='__main__':
    print(json.dumps(verify(),sort_keys=True,separators=(',',':')))
