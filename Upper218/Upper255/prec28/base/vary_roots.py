"""Contact equations with a moving slant. Exact rational outer intervals only."""
from pathlib import Path
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parent))
from paired import *
import local
DOM=span('.12530','.12532')
A0=iv('.125310885334201617261')
HINT=tuple(map(iv,('.03683740805605285','.12569218012275795','.000279759473406514')))
SLOPE=tuple(map(iv,('-1.29','.93','-.00104')))
def mid(t):return I((t.l+t.h)//2,(t.l+t.h)//2)
def enclose(m,radius):return m+I(-radius.h,radius.h)
def narrow(x,y):return I(max(x.l,y.l),min(x.h,y.h))
def inside(s,t,tag):require(s.l<=t.l<=t.h<=s.h,tag)
def apply(x,point):return sum(u*v for u,v in zip(x,point))
def vals(x):return [v.rep() for v in x]
def jetbox(y):return [var(t,i) for i,t in enumerate(y)]
def nearby(f,z,delta):
    # Derivative enclosures via Taylor, besides direct range evaluation.
    d=[narrow(t,u+sum(f.h[ix[i,j]]*x for j,x in enumerate(delta)))
       for i,(t,u) in enumerate(zip(f.d,z.d))]
    return J(narrow(f.v,z.v+sc(d,delta)),d,f.h)

def contact_data(a,E):
    p=circle(-2*a)
    q=turn(v,p)
    n=mirror(q)
    Z,Zb=(half,-a),add(N(-a),v)
    R0=mul(-half/dot(p,f),f)
    s0=(1-sq(half-R0[0])).root()-R0[1]
    m=half-E-dot(e,Z)
    radial=sub(mul(m,e),mul((1-m*m).root(),rot(e)))
    U=add(Z,radial)
    T=meet((half,-s0),Zb)
    zeta=dot(e,T)-half
    rho=2*E/(E+zeta)
    delta=mul(rho,sub(T,U))
    kap=sq(det(e,delta))/(4*E)
    end=2*(1-E)/(1-2*E+(1+4*kap*(1-E)).root())
    ux=sq(radial[1])/(1-radial[0])
    tx=sq(T[1]+s0)/(1+half-T[0])
    x=ux+end*rho*(tx-ux)
    d=U[1]+end*delta[1]+(x*(2-x)).root()
    Nd=N(d)
    sh=half-dot(n,Nd)
    qm=det(n,Nd)-(1-sh*sh).root()
    Y=add(mul(half,n),mul(qm,rot(n)))
    P=meet(U,Nd)
    def intercept(g):
        return dot(turn(g,(O,ONE)),Y)+dot(turn(g,e),P)-dot(turn(g,f),Z)
    ceiling=harmonic(intercept)
    return (ceiling,U,T,Z,Zb,p,q),d,rho,end,(intercept(u),intercept((O,ONE))),add(U,mul(end,delta))

def exact_lower(a,E):return contact_data(a,E)[0]
def top_equations(a,b,c):
    h=h_of(a,b,c)
    _,_,m,R,U,Q,T,gamma=top(h,b,c)
    z=mirror(U)
    return half*half-sq(z[0])-sq(z[1]-b-c),m
def all_eq(a,b,c,E):
    return (*top_equations(a,b,c),exact_lower(a,E)[0])
def inverse(J0):
    a,b=J0[0].d[1:3]
    c,d=J0[1].d[1:3]
    require(J0[2].d[1].ab().h==J0[2].d[2].ab().h==
            J0[0].d[3].ab().h==J0[1].d[3].ab().h==0,'structural zero')
    D=a*d-b*c
    return ((d/D,-b/D,O),(-c/D,a/D,O),(O,O,1/J0[2].d[3]))

def solve_at(t0,steps):
    x=[mid(u+sl*(t0-a)) for u,sl in zip(HINT,SLOPE)]
    for _ in range(steps):
        f=all_eq(*jetbox([t0,*x]))
        mat=inverse(f)
        x=[mid(u-sc(row,[y.v for y in f])) for u,row in zip(x,mat)]
    return x

def piece(t,radii=None,steps=2):
    t0=mid(t)
    x0=solve_at(t0,steps)
    z0=[t0,*x0]
    dy=(t-t0).ab();dy=I(dy.h,dy.h)
    if radii is None:
        radii=[d*dy+iv('1e-25') for d in map(iv,('1.32','.95','.002'))]
    domain=[t]+[enclose(u,v) for u,v in zip(x0,radii)]
    delta=[s-r0 for s,r0 in zip(domain,z0)]
    eq0=all_eq(*jetbox(z0))
    raw=all_eq(*jetbox(domain))
    eq=[nearby(f,g,delta) for f,g in zip(raw,eq0)]
    mat=tuple(tuple(mid(u) for u in row) for row in inverse(eq0))
    require((det(mat[0][:2],mat[1][:2])*mat[2][2]).l>0 or
            (det(mat[0][:2],mat[1][:2])*mat[2][2]).h<0,'nonsingular')
    x=[]
    rows=[]
    errors=[]
    for i,(m,rad,origin) in enumerate(zip(mat,radii,x0)):
        d=[int(j==i+1)-sc(m,[q.d[j] for q in eq]) for j in inds]
        residual=-sc(m,[q.v for q in eq0])
        lip=sum(u.ab()*v for u,v in zip(d[1:],radii))/rad
        offset=residual+sc(d,delta)
        require(lip.h<S and offset.ab().h<rad.l,('inclusion',i,lip,offset,rad,d))
        rows.append((lip.h,offset.ab().h*S//rad.l+1))
        x.append(origin+offset)
        errors.append(residual.ab()/rad)
    slopes=[-sc(m,[v.d[0] for v in eq]) for m in inverse(eq)]
    eps=max(errors,key=lambda v:v.h)/(1-I(0,max(row[0] for row in rows)))
    center_root=[enclose(t,eps*rad) for t,rad in zip(x0,radii)]
    x=[narrow(s,r+sl*(t-t0)) for s,r,sl in zip(x,center_root,slopes)]
    h0=h_of(t0,*center_root[:2])
    hjet=h_of(*jetbox(domain)[:3])
    hrange=narrow(hjet.v,h0+sc(hjet.d,[ONE,*slopes])*(t-t0))
    return dict(t=t,x=x,z0=z0,radii=radii,slopes=slopes,rows=rows,h=hrange,eq=eq,center=center_root,domain=domain)
from functools import lru_cache
@lru_cache(maxsize=1)
def master():
    return piece(DOM,list(map(iv,['.000015','.000011','.00000003'])))
def region(t,radii=None,steps=2):
    q=piece(t,radii,steps)
    for x,y in zip(master()['domain'],[t,*q['x']]):inside(x,y,'root out of master')
    return q
def close_to(t=A0):return region(t,[iv('1e-31')]*3,4)
def subdivisions(n):return ranges(I(DOM.l,DOM.l),I(DOM.h,DOM.h),n)
def show(d):
    return {'a':d['t'].rep(),'root':vals(d['x']),'h':d['h'].rep(),'slopes':vals(d['slopes']),
            'center':vals(d['z0']),'radii':vals(d['radii']),
            'lipschitz_upper':I(0,max(x[0] for x in d['rows'])).rep()[1],
            'inclusion_ratio_upper':I(0,max(x[1] for x in d['rows'])).rep()[1]}
def root_check():
    q=master()
    inside(span('.03682','.03686'),q['x'][0],'b high case')
    inside(span('.12568','.125705'),q['x'][1],'c high case')
    inside(span('-.002','-.0005'),q['slopes'][2],'bottom derivative')
    require(q['slopes'][0].h<0,'b derivative')
    anchor=close_to()
    return {'status':'PASS','master':show(q),'anchor':show(anchor),
            'sections':[show(region(t)) for t in subdivisions(4)]}
if __name__=='__main__':print(json.dumps(root_check(),indent=2))
