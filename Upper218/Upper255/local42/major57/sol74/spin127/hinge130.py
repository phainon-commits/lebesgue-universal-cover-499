"""Exact finite checks for HINGE130. No external data or packages."""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
import json


def require(ok, tag):
    if not ok:
        raise ValueError(tag)


class E:
    """a + b*sqrt(3)/2, a,b rational."""

    def __init__(self, a=0, b=0):
        if isinstance(a, E):
            self.a, self.b = a.a, a.b
            return
        require(not isinstance(a, float) and not isinstance(b, float), "float")
        self.a, self.b = F(a), F(b)

    def __neg__(self):
        return E(-self.a, -self.b)

    def __add__(self, y):
        y = E(y)
        return E(self.a + y.a, self.b + y.b)

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-E(y))

    def __rsub__(self, y):
        return E(y) + (-self)

    def __mul__(self, y):
        y = E(y)
        return E(self.a*y.a + F(3,4)*self.b*y.b, self.a*y.b + self.b*y.a)

    __rmul__ = __mul__

    def __truediv__(self, y):
        y = E(y)
        d = y.a*y.a - F(3,4)*y.b*y.b
        return self*E(y.a/d, -y.b/d)

    def __rtruediv__(self, y):
        return E(y)/self

    def sign(self):
        a,b = self.a,self.b
        if a*b < 0:
            return (1 if a > 0 else -1) * (1 if 4*a*a > 3*b*b else -1)
        return int(a+b > 0) - int(a+b < 0)

    def __lt__(self, y):
        return (self-y).sign() < 0

    def __eq__(self, y):
        return (self-y).sign() == 0

    def down(self):
        # Only for printing. All proof comparisons use sign() directly.
        den = 10**40
        lo = isqrt(3*den*den)//2
        val = self.a + self.b*F(lo + int(self.b < 0),den)
        k = (val*10**18).__floor__()
        require(not self < F(k,10**18) and self < F(k+1,10**18), "display")
        return k


r, f = E(0,1), E(".5")
a = E("0.125310885334202342200325408937543146313652273124842738957858")
R = 2*r/3
alpha = (1-4*a*a)/(1+4*a*a)
gamma = 4*a/(1+4*a*a)
u,v,w,j,p = (E(1),E(0)),(f,r),(-f,r),(-r,f),(alpha,-gamma)


def dot(x,y):
    return x[0]*y[0]+x[1]*y[1]


def J(x):
    return -x[1],x[0]


def S(x):
    return -x[0],x[1]


def lin(a,x,b,y):
    return a*x[0]+b*y[0],a*x[1]+b*y[1]


def step(x,n=1):
    for _ in range(n % 6):
        x = lin(f,x,r,J(x))
    return x


def minus(x,z):
    return lin((1-z*z)/(1+z*z),x,-2*z/(1+z*z),J(x))


q = step(p)


def certify(B=".098", H=".503", low="-.493", z0=".00105",
            e=".0001", eps=".000001"):
    B,H,low,z0,e,eps = map(E, (B,H,low,z0,e,eps))
    Z = (f,-a)
    Q = lin(1,Z,-1,p)
    N = lin(-f,v,-B,j)
    V = lin(f,v,-B,j)
    P,A = (E(".075"),low),(E(0),H)
    pts = [y for x in (Z,Q,N,V,P) for y in (x,S(x))]+[A]
    unit = {(0,1),(0,2),(1,3),(4,6),(5,7)}
    slack = {}
    require(dot(p,p)==1 and dot(q,q)==1 and dot(p,Z)==f and dot(p,Q)==-f,
            "normal")
    require(dot(v,N)==-f and dot(v,V)==f and dot(w,S(N))==-f
            and dot(w,S(V))==f, "centering")
    require(step(v)==w and step(w)==(-u[0],-u[1]), "rotation")
    for i,k in combinations(range(len(pts)),2):
        D = lin(1,pts[i],-1,pts[k])
        d = dot(D,D)
        if (i,k) in unit:
            require(d==1, "unit")
        else:
            require(d < E(".999")*E(".999"), "diameter")
            slack[i,k] = 1-d
    require(len(slack)==50, "pair-count")
    require(E(".23") < 2*a and gamma/(1+alpha)==2*a and E(0)<alpha,
            "cone")
    require(E(0)<z0 and z0 < E(".1") and E(".23") < 2-2*r, "angles")
    cuts = (z0,E(".1"),E(".2"),E(".23"),2-2*r)
    require(minus(u,cuts[-1])==(r,-f), "angle-end")
    endpoint = []
    for i,(x,y,t,c) in enumerate(((Z,V,S(N),f),(Z,S(Q),S(N),f),
                                   (Z,S(Q),P,f),(Q,S(Q),P,1+f))):
        values = []
        for z in cuts[i:i+2]:
            b = c+dot(minus(u,z),x)-dot(minus(v,z),y)+dot(minus(w,z),t)
            require(b < E("-.000145"), "endpoint")
            values.append(b.down())
        endpoint.append(values)
    require(dot(u,Z)-dot(v,V)+dot(w,S(N))==-f and
            dot(J(u),Z)-dot(J(v),V)+dot(J(w),S(N))==2*B-a, "atan-zero")
    require(E(".07") < 2*B-a-f*z0, "germ")
    require(E(0)<eps and 3*(R-f)<1 and 3*R<2 and
            E(0)<(1-eps)*E(".035")-2*eps and
            E(".00014")<(1-eps)*E(".000145")-eps, "blend")
    tilt = e*R/(a+r/3)
    require(E(0)<e and tilt<E(".00014"), "tilt")
    tmax = E(".0021")
    require(2*z0==tmax and (1+R)*f<E(".8")
            and (R+R)*tmax+f*tmax*tmax<E(".0025"), "move")
    require(E(0)<a and a<r/3 and E(0)<B and B<r/3, "frame")
    forbidden = []
    for k,n,x in ((2,step(q,3),A),(3,step(q,3),S(Q)),(4,p,A),(5,p,S(Q))):
        h = (1-eps)*dot(n,step(x,k))
        require(E(".5027") < h, "far")
        forbidden.append(h.down())
    ET = (-f,r/3)
    require(E(".577") < -dot(p,ET) and gamma*(a+r/3) < E(".20"),
            "static")
    rates = []
    for h in (E(0),eps):
        b,d = (1-h)*B+h*r/3,-(1-h)*a+h*r/3
        Y1 = step(lin(1-h,Q,h,ET))
        X1 = (-b,-3*b/(2*r))
        Y0 = (f,d)
        X0 = (d,(d+2*b)/(2*r))
        v1 = -dot(q,lin(1,X1,1,J(Y1)))
        v0 = -dot(p,lin(1,X0,1,J(Y0)))
        require(-dot(q,Y1)==(1-h)*f-h*dot(p,ET) and
                dot(p,Y0)==f-h*gamma*(a+r/3), "support")
        require(E(".28")<v1 and E(".24")<v0, "rate")
        rates.append([v1.down(),v0.down()])
    require(E(".10")<f*E(".24")-E(".8")*tmax, "final")
    return {"pairs":len(unit)+len(slack), "diameters":sorted(unit),
            "squared_slack":min(slack.values()).down(),
            "angular_upper_formula_at_endpoints":endpoint,
            "tilt_bound":tilt.down(), "far_witness":forbidden,
            "rates":rates}


def verify():
    data = certify()
    bad = (("diameter",dict(low="-.496")),
           ("endpoint",dict(B=".08")),
           ("endpoint",dict(z0=".0008")),
           ("blend",dict(eps=".001")),
           ("tilt",dict(e=".00011")),
           ("far",dict(H=".502")))
    rejected = []
    for tag,changes in bad:
        try:
            certify(**changes)
        except ValueError as exc:
            if str(exc)!=tag:
                raise
            rejected.append([tag,changes])
        else:
            raise RuntimeError(("accepted",changes))
    return {"arithmetic":"Q(sqrt(3)); displayed values floored at 10^-18",
            "certificate":data,"negative_controls":rejected}


if __name__=="__main__":
    print(json.dumps(verify(),ensure_ascii=True,indent=2))
