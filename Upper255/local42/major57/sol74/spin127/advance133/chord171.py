"""Closed-interval checks for the three-angle reduction on the critical box.

Uses only outward arithmetic, vectors and rotations from the original engine.
No call to its verify(), root solver, geometry search or polygon integration.
"""
import json
import sys
from fractions import Fraction as Q
from pathlib import Path

sys.path.insert(0,str(Path(__file__).resolve().parents[5]/'prec28/base/source'))
from geometry import Interval as I,vec,rotate,rotation_from_half_tangent as rot


def span(lo,hi):
    x,y=I.of(lo),I.of(hi)
    if x.lo>y.hi:
        raise ValueError('span')
    return I(x.lo,y.hi)


A=span('.125310885334','.125310885335')
E=span('.0002946751037390184899','.0002946751037390184900')
G=span('.052865428334900335','.052865428334900338')
# Outward enlargement of the two root bands in VARY section 1.
B0=span('.036824','.036855')
C0=span('.125680','.125703')
r=I.of(3).sqrt()/2
H=Q(1,2)
u,v,w=vec(1,0),vec(H,r),vec(-H,r)
j,k=v.j(),-w.j()
f,e=vec(-r,H),vec(-r,-H)


def circles(P,Q0):
    b=Q0-P
    return (P+Q0)/2+b.j()*(1/b.norm_sq()-Q(1,4)).sqrt()


def N(b):
    return j*b-v/2


def W(y):
    return w*(2*w.dot(y))-y


def run(a=A,eps=E,tg=G,*,projection='.00373',e_guard='.00380'):
    cert={}
    vals={}
    def gt(tag,x,y=0):
        d=I.of(x)-Q(y)
        if d.lo<=0:
            raise ValueError(tag)
        if tag in cert:
            raise ValueError('repeat '+tag)
        cert[tag]=d.bounds()
    def band(tag,x,lo,hi):
        gt(tag+' lower',x,lo)
        gt(tag+' upper',Q(hi)-x)
        vals[tag]=x.bounds()

    gt('positive E',eps)
    gt('E size',Q('.0003')-eps)
    gt('gamma positive',tg)
    cg,sg=rot(I(tg.hi,tg.hi))
    cmin,smin=rot(I(tg.lo,tg.lo))
    gt('double angle',1-2*sg.sq()-r)
    cp,sp=rot(2*a)
    cs,ss=r*cp+sp/2,cp/2-r*sp
    gt('small sigma',ss)
    gt('sigma cosine',cs)
    p=vec(cp,-sp)
    q=rotate(p,H,r)
    n=v*(2*v.dot(q))-q
    em=rotate(e,cs,-ss)
    Z=vec(H,-a)
    Zb=N(-a)+v
    R0=f/(2*cs)
    s0=(1-(H-R0.x).sq()).sqrt()-R0.y
    band('s0',s0,'.1091','.1092')
    Zs=vec(H,-s0)
    m=H-eps-e.dot(Z)
    U=Z+e*m-e.j()*(1-m.sq()).sqrt()
    T=circles(Zs,Zb)
    for name,z,c0 in [('U',U,Z),('T',T,Zs)]:
        gt(name+' left',-z.x,'.49')
        gt(name+' below Zs',Zs.y-z.y)
        gt(name+' E minus',em.dot(z)-H,e_guard)
        # Equality here follows from the exact unit radius.
        xi=(z.y-c0.y).sq()/(Q(3,2)-z.x)
        gt(name+' horizontal',xi)
        if name=='U':
            xu=xi
        else:
            xt=xi
    gt('U below center',Z.y-U.y)
    gt('U clears disk',(T-Zs).dot(U-T))
    l=R0-Zs
    gt('normal up',l.y)
    gt('normal f',l.dot(f))
    gt('F dual',l.dot(f.j())*cs-l.dot(f)*ss)

    # Curves, radial cases and the disk tests in the later motions.
    gt('v.Jq',v.dot(q.j()))
    gt('T.Jq',(T-Zb).dot(q.j()))
    gt('chord length',U.y-T.y)
    gt('chord width',xt-xu)
    sl=(xt-xu)/(U.y-T.y)
    wall=vec(-1,-sl)/(1+sl.sq()).sqrt()
    band('ny',wall.y,'-.056','-.055')
    normals=[-u,U-Z,wall,T-Zb,-q,-v]
    for i,m0 in enumerate(normals[1:-1]):
        gt('sector left '+str(i),(-u).det(m0))
        gt('sector right '+str(i),m0.det(-v))
    for i,(m0,m1) in enumerate(zip(normals,normals[1:])):
        gt('order '+str(i),m0.det(m1))
    gt('radial',wall.dot(U))
    for d0,z0 in [('-.085','.00111'),('-.078','.0015'),('-.023','.0045'),
                  ('-.020','.0047'),('-.015','.0049'),('.012','.0065'),
                  ('.016','.0067'),('.022','.007')]:
        gt('disk '+d0,wall.dot(U-vec(H,d0))-1,z0)

    # The exact chord pair constraint of SHARP_UPPER section 3.
    h=e.dot(T)-H
    gt('cut height',h-eps)
    cap=2*eps/(eps+h)
    band('rho',cap,'.130','.131')
    delta=vec(xt-xu,T.y-U.y)*cap
    kap=e.j().dot(delta).sq()/(4*eps)
    band('kappa',kap,'.00115','.00116')
    end=2*(1-eps)/(1-2*eps+(1+4*kap*(1-eps)).sqrt())
    ft=1+2*kap*end-2*eps*(1-end)
    rate=(1-2*kap*end-2*eps*(1-end))/ft

    gt('F_t',ft)
    band('B_c',end,'.998848','.998850')
    band('d_c',rate,'.99540','.99541')
    last=U+delta*end
    xi=xu+delta.x*end
    def disk_root(q):
        return (q*(2-q)).sqrt()
    r0=disk_root(xu)
    rb=disk_root(xi)
    fp0=delta.y+(1-xu)*delta.x/r0
    fp1=delta.y+(1-xi)*delta.x/rb
    gt('f0 slope',fp0)
    gt('f1 slope',fp1)
    D=last.y+rb
    band('D1',D,'-.12021','-.12020')
    band('D1+a',D+a,0,'.00511')
    sig=H-n.dot(N(D))
    band('longitudinal',sig,0,1)
    gt('n.j',n.dot(j))
    root=(1-sig.sq()).sqrt()
    qm=n.j().dot(N(D))-root
    C=sig*n.dot(j)/root-n.j().dot(j)
    band('q_m',qm,'.06048','.06049')
    band('C',C,'5.90','5.91')
    Y=n/2+n.j()*qm

    # Section 6.1 supplies upper bounds in the full angular interval.
    P=circles(U,N(D))
    p1,p2=P-U,P-N(D)
    det=p1.det(p2)
    gt('basis',det)
    band('p2.j',p2.dot(j),'-.015',0)
    gt('p1.delta',-p1.dot(delta))
    Z1=vec(H,D)
    Bg=rotate(-e,cg,sg)
    mu=p1.det(Bg)/det
    band('mu',mu,0,'.25')
    amin=Q('.0017')

    for tag,c,s in [('0 ',I.of(1),I.of(0)),('g ',cg,sg)]:
        Bh=rotate(-e,c,s)
        Ah=rotate(vec(0,1),c,s)
        Fh=rotate(f,c,s)
        gt(tag+'lambda',Bh.det(p2))
        gt(tag+'mu',p1.det(Bh))
        gt(tag+'d mu',p1.dot(Bh))
        gt(tag+'A.n',Ah.dot(n))
        gt(tag+'A.Jn',Ah.dot(n.j()))
        gt(tag+'F.y',Fh.y)
        gt(tag+'s_A',Ah.dot(Y)-H,amin)
        gt(tag+'d B.P',Bh.j().dot(P))
        gt(tag+'minus d F.Z1',-Fh.j().dot(Z1))
        for i,y in enumerate((U,last)):
            base=tag+str(i)+' '
            # At 0,U both identities follow from e.U = 1/2-E.
            if tag=='0 ' and i==0:
                continue
            gt(base+'s_B',Bh.dot(W(y))-H+eps)
            gt(base+'rotation',e.dot(y)*c-e.j().dot(y)*s-H+eps)
    gt('s_F',Q('.007')-H-f.dot(Z1))
    ref=cg*(-e).dot(P)+sg*(-e).j().dot(P)-H
    band('s_B reference',ref,0,'.01290')
    gt('s_B bound',Q('.013')-Q('.01290')-Q('.25')*Q('.015')*Q('.00511'))
    # s_A = s_B+s_F > 0 and s_F < .007.
    gt('norm',Q('.0204')**2-Q(4,3)*(Q('.013')**2+Q('.013')*Q('.007')+Q('.007')**2))
    d0=-r/2+C0/2+(1-(Q(3,4)+r*C0).sq()).sqrt()
    top=circles(N(-B0),k*d0-w/2)

    gt('U.x',-top.x)
    gt('U.y',top.y)
    floor=top.y*cg+top.x*sg-Q('.0204')-H
    gt('projection',floor,projection)
    vals['projection']=floor.bounds()
    for i,y in enumerate((U,last)):
        gt('anchor '+str(i),(-e).j().dot(W(y))-2*eps.sqrt())
    gt('acute',cg*cs-sg*ss)
    gt('angle sine',Q('.152')-sg*cs-cg*ss)
    gt('return contact',Q('.109')-Q('.152')/(2*r)-Q('.0204'))
    gt('D1 threshold',-D-Q('.109'))
    gt('positive coefficient',cg/(2*r)-sg)
    fold=amin*(cg/(2*r)-sg)-eps*(1/(2*r)+sg)-eps
    gt('half turn',fold,'.00028')
    vals['half_turn']=fold.bounds()
    vals['angle_sine']=(sg*cs+cg*ss).bounds()

    ct=r*cmin+smin/2
    st=cmin/2-r*smin
    gt('tau',st)
    gt('psi',ct-cp)
    gt('third sign',H*ct-D*st-H)
    gt('s_u',Q('.016')-((1+4*a.sq()).sqrt()-1)/2)
    gt('third raw',Q('.095')-H*st-D*ct)
    gt('third final',Q('.115')-Q('.095')-Q('.016')/r)
    gt('third lower',-D-Q('.115'))
    gt('third upper',a-Q('.115'))
    return dict(margins=cert,values=vals)



def main():
    full=run()
    bad=[]
    for label,fn in [
        ('span',lambda:span('.061','.060')),
        ('positive E',lambda:run(eps=I.of(0))),
        ('E size',lambda:run(eps=I.of('.0003'))),
        ('gamma positive',lambda:run(tg=span('0','.06'))),
        ('double angle',lambda:run(tg=I.of('.2'))),
        ('U E minus',lambda:run(e_guard='.00381')),
        ('projection',lambda:run(projection='.007')),
        ('mu upper',lambda:run(tg=I.of('.080'))),
    ]:
        try:
            fn()
        except ValueError as ex:
            if str(ex)!=label:
                raise ValueError('wrong rejection '+str(ex)+' vs '+label) from None
            bad.append(label)
        else:
            raise RuntimeError('wrong acceptance '+label)
    return dict(status='PASS',conditional_on='sign alternative at each double lower chord',
                a=A.bounds(),inset=E.bounds(),half_tangent=G.bounds(),
                fields=len(full['margins']),full=full,rejected=bad)


if __name__=='__main__':
    print(json.dumps(main(),sort_keys=True))
