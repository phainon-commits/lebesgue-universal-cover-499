"""Fourth root fallback for the lower chord, with outward fixed point intervals."""
import sys,json
from pathlib import Path
H0=Path(__file__).resolve().parent
sys.path.insert(0,str(H0))
from chord152 import (iv,I,span,mag,SCALE,H,O,r,N0,V,W,F,D,j,k,J,dot,turn,
    add,sub,mul,norm,absvec,det,lt,meet,check,base,TAN,A,line,vertex,show,
    geometry_area,depth)

E0='.0002872'
X=iv('0.176')


def unit(z):
    return ((1-z*z)/(1+z*z),2*z/(1+z*z))


def deal(a=span('.125310885334','.125310885335'),e=iv(E0),t=iv(TAN)):
    b=base(a,e,t)
    lt(b['D1'],'-.1203','D1')
    lt(b['p'][1],0,'p')
    for var in ('ze','den','qm','dc','C','f0','f1','lam','mu','gap'):
        lt(0,b[var],var)
    for x in (b['n'],J(b['n'])):
        lt(0,dot(x,b['A1']),'An')
    lt(dot(b['p1'],b['Delta']),0,'disk1')
    lt(dot(b['p2'],j),0,'disk2')
    lt(0,b['F1'][1],'Fy')
    lt(b['gap'],'.00008475','price')
    lt('.000457',b['M'],'M')
    lt('.827',b['CA'],'CA')
    g=iv('.00008475')
    sm=g/b['M']
    dd=sm*b['f0']
    db=(g+dd*b['F1'][1])/b['CA']
    rF=b['F1'][1]*dd
    rA=g+rF-b['mu']*dot(b['p2'],j)*db
    shift=(rA*rA+((rF+g+rA/2)/r)*((rF+g+rA/2)/r)).root()
    A1=b['A1']
    def mat(z):
        return -dot(A1,z),dot(J(A1),z)
    offset=b['sA'],(b['sA']/2-b['sF'])/r
    def pose(z):
        return add(mat(z),offset)
    b0=dot(j,pose(b['P']))
    b1=(2*g/b['lam']).root()+sm*norm(b['Delta']).root()+shift
    c2=dot(k,pose(b['Z']))+(2*g).root()+dd+shift
    d2=pose(b['Y'])[1]-(2*g).root()-g/dot(A1,b['n'])-shift
    e2=absvec(sub((iv('.47847'),iv('.20906')),pose(b['Nd'])))+db+shift
    m=add(mul(-b['p'][0],A1),mul(b['p'][1],J(A1)))
    xi=dot(m,mul(-1,W)),det(mul(-1,W),m)
    z=unit(X)
    bmin=b['D1']-db
    bx=span(bmin,b['D1'])
    x=add(b['U'],mul(span(0,sm),b['Delta']))
    # If g(xi)>=0 then h'(p)<1/2.
    cut=x[0]+H+(x[1]+a)*xi[1]+dot(b['p'],offset)+shift
    # At zeta, g(zeta)>0 independently.
    y=turn(z,W)
    co=-dot(y,b['p'])
    si=dot(y,J(b['p']))
    lt(0,co,'F cos')
    lt(0,si,'F sin')
    fslack=a-(-2*b['p'][1]*dd).root()
    v0=x[0]+H
    end=2*e
    Du=2*(det(z,(r,H))*v0+z[1]*end)
    anchor=v0*z[0]+(x[1]-bx)*z[1]-Du+co*H+si*fslack-H
    return locals()

def contacts(B,n=12):
    check(type(n)==int and n>=1,'mesh')
    b=B['b']
    x=B['x']
    p=b['p']
    bb=B['bx']
    z0=B['xi']
    lower=z0[1]/(1+z0[0])
    z=unit(X)
    lt(0,z0[0],'xi cos')
    lt(0,lower,'xi')
    lt(lower,X,'angles')
    lt(0,z[0],'zeta')
    lt(0,det(z,(r,H)),'fan-u')
    lt(0,det(z,(p[0],-p[1])),'fan-v')
    e0=x[0]+H
    e1=2*B['e']
    e2=(b['a']+bb)*(-p[1])
    lt(0,e0,'base u')
    lt(0,e2,'base v')
    out=[]
    for i in range(n):
        y0=lower+(X-lower)*i/n
        y1=lower+(X-lower)*(i+1)/n
        c,s=unit(span(y0,y1))
        su=c*H-r*s
        sv=-p[1]*c-p[0]*s
        lt(0,su,'su')
        lt(0,sv,'sv')
        f=H*(1-c)+e0*c+x[1]*s-span(0,2*(su*e0+s*e1))
        g=H*(1-c)+bb*s-span(0,s*e2/(-p[1]))
        du=-x[0]*s+x[1]*c+span(-e1/su,e0/s)-(2*g-f)/(2*r)
        dv=H*s+bb*c+span(-e2/sv,0)-(g-2*f)/(2*r)
        lt(mag(du),'.115','u derivative')
        lt(mag(dv),'.115','v derivative')
        out.append((du,dv))
    return {k:I(min(d[j].l for d in out),max(d[j].h for d in out)) for j,k in enumerate(('Du','Dv'))}


def full(E=iv(E0),T=iv(TAN),n=12):
    b=deal(e=E,t=T)
    lt('.065',b['b0']-b['b1'],'B low')
    lt(b['b0']+b['b1'],'.098','B high')
    lt(b['c2'],'-.063','C high')
    lt('-.013',b['d2'],'D low')
    lt(b['e2'],'.0022','N ball')
    lt(b['cut'],'-.00140','C slack')
    lt('.0027',b['anchor'],'fourth')
    l=contacts(b,n)
    return dict(**l,**{k:b[k] for k in ('shift','dd','db','cut','anchor','c2','d2','e2','sm')},
                bl=b['b0']-b['b1'],bh=b['b0']+b['b1'],M=b['b']['M'],L=b['b']['gap'],CA=b['b']['CA'])
def rowcheck(t):
    if type(t)!=list or len(t)!=3 or not all(type(z)==int for z in t):
        raise ValueError('line type')
    x,y,b=t
    if b<=0 or x==y==0:
        raise ValueError('degenerate')
    # Five exact walls by rounding on [-1,1]^2.
    K=10**26
    if abs(x)*2 in (K,2*K):
        for p in [(iv(1),O),(iv(-1),O),V,W,mul(-1,W)]:
            if (H*K+mag(x-K*p[0])+mag(y-K*p[1])).h<=SCALE*b:
                return 'wall'
    # The nonparallel inequalities use the actual normal, not its angle tag.
    n=x*x+y*y
    def price(rem,k=1000000):
        return rem>=0 and rem*rem>=k*k*n
    def ok(center):
        rem=SCALE*b-center.h
        return price(rem,SCALE)
    if y<=0 and x<0:
        if price(1000*b-500*x+13*y,1000):
            return 'minus-u'
        if price(100000*b-47847*x-20906*y,100220):
            return 'N'
        v=dot(t,V)
        l=dot(t,j)
        if v.h<=0 and l.h<=0 and ok(iv('.49991525')*v+iv('.065')*l):
            return 'tilt'
    if y<0 and x>0:
        # Use the strict p slack and either of the two w faces.
        if pcone(t):
            return 'C'
    if y>0:
        v,l=dot(t,V),dot(t,j)
        if v.l>=0 and l.l>=0 and ok(-H*v+iv('.098')*l):
            return 'right'
        w,ell=dot(t,W),dot(t,k)
        if ell.l>=0 and ok(-H*w-iv('.063')*ell):
            return 'left'
    raise ValueError('uncovered normal')



def pcone(m):
    a=iv(A)
    p=((1-4*a*a)/(1+4*a*a),-4*a/(1+4*a*a))
    a1=det(m,W)
    if a1.l<0:
        return False
    # m=alpha p+beta w. The determinant det(p,w) is positive.
    den=det(p,W)
    lt(0,den,'cone')
    return (iv('.4986')*a1+H*mag(det(p,m))).h<=(den*m[2]).l


def revised(base_rows):
    check(sum(x[1]=='UeTe' for x in base_rows)==1,'chord')
    return [line(iv(E0)) if x[1]=='UeTe' else x[0] for x in base_rows]


def controls():
    data=deal()
    errs=[]
    for key,checkfn in (
        ('gap',lambda:full(E=iv('.0002790'))),
        ('price',lambda:full(E=iv('.00028723'))),
        ('price',lambda:full(T=iv('.055'))),
        ('mesh',lambda:full(n=True)),
        ('mesh',lambda:full(n=0)),
        ('u derivative',lambda:full(n=2)),
        ('angles',lambda:contacts(dict(data,xi=unit(iv('.19'))))),
        ('xi',lambda:contacts(dict(data,xi=unit(iv('-.01'))))),
        ('base u',lambda:contacts(dict(data,x=(iv('-.501'),iv('-.133'))))),
        ('base v',lambda:contacts(dict(data,bx=iv('-.13')))),
        ('chord',lambda:revised([])),
        ('chord',lambda:revised([[[], 'UeTe']]*2)),
        ('line type',lambda:rowcheck([1,2,True])),
        ('line type',lambda:rowcheck([1,3])),
        ('degenerate',lambda:rowcheck([0,0,1])),
        ('uncovered normal',lambda:rowcheck([10**26,0,5*10**25-1])),
        ('uncovered normal',lambda:rowcheck([882,-471,498])),
        ('uncovered normal',lambda:rowcheck([-1000,-13,490])),
        ('uncovered normal',lambda:rowcheck([-5000,-8662,4999])),
        ('uncovered normal',lambda:rowcheck([4999,8661,4899])),
        ('uncovered normal',lambda:rowcheck([-4980,8667,4899]))):
        try:
            checkfn()
        except ValueError as ex:
            check(str(ex)==key,'wrong refusal '+key+' got '+str(ex))
            errs.append(key)
        else:
            raise ArithmeticError('missed '+key)
    return errs


def audit():
    res=full()
    return dict(status='PASS',bounds={k:v.rep() for k,v in res.items()},
                line=line(iv(E0)),rejected=controls())


if __name__=='__main__':
    print(json.dumps(audit(),sort_keys=True))
