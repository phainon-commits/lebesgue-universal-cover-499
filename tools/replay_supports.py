"""Independent integer replay of the support certificates, without Lean or
the search program. Each pair of integers encloses 10**48 times a real.
A success here is a diagnostic. The Lean proofs are self-contained.
"""
import ast
import json
from math import isqrt
from pathlib import Path

root = Path(__file__).resolve().parents[1]
D = 10**48
G = 10**12

def require(condition, message):
    if not condition:
        raise ValueError(message)

class I:
    __slots__ = ("lo","hi")
    def __init__(self, lo, hi=None):
        self.lo, self.hi = lo, lo if hi is None else hi
        require(self.lo <= self.hi, "invalid interval")
    def __neg__(self): return I(-self.hi,-self.lo)
    def __add__(self,y): return I(self.lo+y.lo,self.hi+y.hi)
    def __sub__(self,y): return self+(-y)
    def __mul__(self,y):
        p = [a*b for a in (self.lo,self.hi) for b in (y.lo,y.hi)]
        return I(min(p)//D, -(-max(p)//D))
    def __truediv__(self,y):
        require(y.lo > 0, "division by a nonpositive interval")
        return self * I(D*D//y.hi,-(-D*D//y.lo))
    def sq(self):
        if self.lo <= 0 <= self.hi:
            return I(0,-(-max(self.hi,-self.lo)**2//D))
        return self*self
    def sqrt(self):
        require(self.lo >= 0, "negative square-root input")
        s = isqrt(self.hi*D)
        return I(isqrt(self.lo*D),s+(s*s<self.hi*D))

class V:
    __slots__ = ("x","y")
    def __init__(self,x,y): self.x,self.y=x,y
    def __neg__(self): return V(-self.x,-self.y)
    def __add__(self,y): return V(self.x+y.x, self.y+y.y)
    def __sub__(self,y): return self+(-y)
    def scale(self,r): return V(self.x*r, self.y*r)
    def rot(self): return V(-self.y,self.x)
    def dot(self,y): return self.x*y.x+self.y*y.y
    def cross(self,y): return self.x*y.y-self.y*y.x
    def norm(self): return (self.x.sq()+self.y.sq()).sqrt()
    def mul(self,y): return self.scale(y.x)+self.rot().scale(y.y)

def rat(n,d=1): return I(n*D//d,-(-n*D//d))
def vec(x,y): return V(I(x),I(y))
zero,one,half = rat(0),rat(1),rat(1,2)
root3half = rat(3,4).sqrt()
u,v,w = V(one,zero),V(half,root3half),V(-half,root3half)
j,k = v.rot(),-w.rot()
a = rat(1253112450849061,10**16)
b0,c0 = rat(368374080560408,10**16),rat(1256921801227605,10**16)
bv = rat(-612027335358113166155418892185,10**31)
eps = rat(279759,10**9)
def M(d): return V(-half,d)
def N(b): return v.scale(-half)+j.scale(b)
def L(c): return w.scale(-half)+k.scale(c)
def cap(c): return L(c).y+(one-(L(c).x+half).sq()).sqrt()
def meet(m,l):
    h=l-m
    return (m+l).scale(half)+h.rot().scale((one/h.dot(h)-half.sq()).sqrt())
def turn(t):
    return V((one-t.sq())/(one+t.sq()),(t+t)/(one+t.sq()))
da,d0 = cap(a),cap(c0)
Q,H,H0 = L(a),L(da),L(d0)
p = turn(-(a+a))
q = v.mul(p)
A = V(-q.x*half+q.y*root3half,q.x*root3half+q.y*half)
e,f = V(-root3half,-half),V(-root3half,half)
Z,Zb = V(half,-a),N(-a)+v
R0 = f.scale(half/(-p).dot(f))
s0 = (one-(half-R0.x).sq()).sqrt()-R0.y
m = half-eps-e.dot(Z)
Ue = Z+e.scale(m)-e.rot().scale((one-m.sq()).sqrt())
Te = meet(V(half,-s0), Zb)
R,U = meet(N(b0),L(c0)),meet(N(-b0),H0)
I0,B,T = meet(N(a),Q),meet(N(bv),H),meet(N(-bv),Q)
nl,nr = -(Te-Ue).rot(),-(U-R).rot()
ll,ru = (nl,nl.dot(Ue)),(nr,nr.dot(R))

def guard(n): return (n,half)
def cut(c,n): return (n,n.norm()+n.dot(c))
def arc(n,d,c,t):
    if n.dot(t).lo < 0: return False
    norm_upper = I(0,-(-(n.x.hi**2+n.y.hi**2)//D)).sqrt()
    return (n.dot(c)+norm_upper).hi <= d
def cone(n,d,first,second):
    (a,x),(b,y) = first,second
    det,s,t = a.cross(b),n.cross(b),a.cross(n)
    return (det.lo>0 and s.lo>=0 and t.lo>=0 and
            (s*x+t*y).hi <= (det*I(d)).lo)
def outer(tag,n,d):
    if tag == 0: return arc(n,d,Z,V(zero,-one))
    if tag == 1: return cone(n,d,(Ue-Z,one+(Ue-Z).dot(Z)),ll)
    if tag == 2: return arc(n,d,Zb,q.rot())
    if tag == 3: return cone(n,d,guard(-q),guard(-v))
    if tag == 4: return cone(n,d,guard(-v),guard(-w))
    if tag == 5: return arc(n,d,M(a),-p.rot())
    if tag == 6: return cone(n,d,guard(p),guard(u))
    if tag == 7: return cone(n,d,guard(u),guard(v))
    if tag == 8: return arc(n,d,N(a),j)
    if tag == 9: return arc(n,d,H,k)
    if tag == 10:return cone(n,d,guard(w),guard(-u))
    if tag == 11:return cone(n,d,guard(u),(V(zero,one),one))
    raise ValueError("unknown case")
def single(n,d):
    return [
        cone(n,d,guard(A),guard(w)),
        arc(n,d,Q,k) or cone(n,d,cut(N(a),I0-N(a)),cut(Q,I0-Q)),
        cone(n,d,cut(N(bv),B-N(bv)),cut(H,B-H)),
        cone(n,d,cut(N(-bv),T-N(-bv)),ru) or cone(n,d,ru,cut(H0,U-H0)) or arc(n,d,H0,k)
    ]

def joint(P,d,record):
    n,m,s,t,v = [vec(*q) for q in record[:5]]
    r = I(record[5])
    if r.lo < 0: return -1
    unit = I(-D,D)
    box = V(unit,unit)
    const = sum((h.norm() for h in (n,m,s,t,v)),zero)-r*ru[1]
    origins = (n+s).dot(N(zero))+(m+t-v).dot(L(zero))+v.dot(M(zero))
    coords = ((n-s).dot(j)*I(-D,-b0.lo)+(m-v).dot(k)*I(-D,da.hi)
              +(t.dot(k)+v.y)*unit)
    residual = (P-n-m).dot(box)+(nr.scale(r)-s-t).dot(box)
    return d-(const+origins+coords+residual).hi

def main():
    data = json.loads((root/"data/polygon.json").read_text("utf8"))
    vertices = data["vertices"]
    planes = [(vec((y2-y)*G**3,(x-x2)*G**3), (x*y2-x2*y)*G**2)
              for ((x,y),(x2,y2)) in zip(vertices,vertices[1:]+vertices[:1])]
    src = (root/"LebesgueCover/EdgeData.lean").read_text("utf8")
    records = ast.literal_eval(src.split("def jointList : List Joint := ",1)[1].split("\ndef outerTags",1)[0].strip())
    tags = [0]*14+[1]+[2]*29+[3,4,4]+[5]*31+[6,11,7]+[8]*265+[9]*91+[10]*3
    require((len(planes),len(tags),len(records))==(499,440,59),"length mismatch")
    for offset,tag in enumerate(tags):
        i = offset if offset < 346 else offset+59
        require(outer(tag,*planes[i]),f"outer test failure {i}, case {tag}")
    slack = []
    for i,record in enumerate(records,346):
        n,d = planes[i]
        ways = single(n,d)
        require(all(ways),f"single-body failure {i} {ways}")
        margin = joint(n,d,record)
        require(margin>=0,f"joint failure {i} margin={margin}")
        slack.append((margin,i))
    n,d=planes[346]
    require(not all(single(n,0)),"accepted invalid offset for single-body")
    require(joint(n,0,records[0])<0,"accepted invalid offset for joint")
    require(joint(n,d,records[0][:5]+(-1,))<0,"accepted negative multiplier")
    print(json.dumps(dict(edge_count=len(planes),outer=len(tags),single_by_case=[len(records)]*4,
        joint=len(slack),decimal_places=48,minimum_joint_offset_margin_integer=min(slack)[0],
        minimum_margin_edge_zero_based=min(slack)[1],negative_controls_rejected=3),indent=2))

if __name__ == "__main__": main()
