"""Two reflected positions at the three-event limit, using exact decimal intervals."""
import json
import sys
from pathlib import Path

sys.path.insert(0,str(Path(__file__).resolve().parents[5]/'poly58'))
from chord152 import (I,iv,span,H,O,r,j,k,V,W,J,dot,det,turn,norm,add,sub,mul,
                      base,left,mag,lt,meet,check,A as A_FIX)
sys.path.insert(0,str(Path(__file__).resolve().parent))
from exact171 import enclosure,GT

A=iv(A_FIX)
E,HM,T=enclosure()
G=GT
TILT=iv('.0001')/(A+r/3)


def unit(t):
    return ((1-t*t)/(1+t*t),2*t/(1+t*t))


def geometry(a=A,e=E,g=G):
    b=base(a,e,g)
    p,n=b['p'],b['n']
    U,v=b['U'],b['Delta']
    for label in ['f0','f1','qm','dc','C','den','ze']:
        lt(0,b[label],label)
    lt(0,v[0],'x step')
    lt(v[1],0,'y step')
    lt(dot(b['p1'],v),0,'p1')
    lt(dot(b['p2'],j),0,'p2')
    lt(0,b['gap'],'positive gap')
    lt(b['gap'],'.000168','gap')
    lt(b['D1'],'-.12020','D1')
    lt('.06045',b['qm'],'Q')
    pplus=p[0],-p[1]
    psi=turn(unit(g),pplus)
    xi=turn((r,-H),psi)
    tau=turn((r,H),unit(-g))
    tlo=xi[1]/(1+xi[0])
    thi=tau[1]/(1+tau[0])
    lt(0,tlo,'xi')
    lt(tlo,'.049','delta left')
    lt('.05',g,'delta right')
    lt(g,thi,'tau')
    lt(thi,2*a,'psi')
    lt(0,xi[0],'xi cosine')
    lt(0,tau[0],'tau cosine')
    # Critical top angle in SHARP_UPPER section 2.
    bt=span('.036824','.036855')
    ct=span('.125680','.125703')
    root=iv('.75')+r*ct
    dt=-r/2+ct/2+(1-root*root).root()
    Ut=left(sub(mul(-bt,j),mul(H,V)),sub(mul(dt,k),mul(H,W)))
    zt=sub(mul(2*dot(Ut,V),V),Ut)
    tg0=(zt[1]-bt-ct)/(H+zt[0])
    lt('.049',tg0,'delta tangent')
    lt(tg0,'.05','delta tangent')
    return dict(b=b,xi=xi,tau=tau,tlo=tlo,thi=thi,tg0=tg0)


def roots(d,n=36):
    check(type(n)==int and n>=1,'mesh')
    b=d['b']
    x=add(b['U'],mul(span(0,b['Bc']),b['Delta']))
    y=span(-b['a'],b['D1'])
    p=b['p']
    h=x[0]+H
    u=2*b['E']
    v=(b['a']+b['D1'])*(-p[1])
    lt(0,h,'height')
    lt(0,v,'contact')
    I0,I1=d['tlo'],d['thi']
    du,dv=[],[]
    for i in range(n):
        c,s=unit(span(I0+(I1-I0)*i/n,I0+(I1-I0)*(i+1)/n))
        su=c*H-r*s
        sv=-p[1]*c-p[0]*s
        lt(0,su,'angle u')
        lt(0,sv,'angle v')
        a0=H*(1-c)+h*c+x[1]*s-span(0,2*(h*su+s*u))
        b0=H*(1-c)+y*s-span(0,s*v/(-p[1]))
        d0=-x[0]*s+x[1]*c+span(-u/su,h/s)-(2*b0-a0)/(2*r)
        d1=H*s+y*c+span(-v/sv,0)-(b0-2*a0)/(2*r)
        lt(mag(d0),'.115','contact u')
        lt(mag(d1),'.115','contact v')
        du.append(d0)
        dv.append(d1)
    def union(rows):
        return I(min(w.l for w in rows),max(w.h for w in rows))
    return dict(u=union(du),v=union(dv),old_delta=d['tg0'],low=I0,high=I1)


def cap(b,F,px,slope,coef,budget,s0):
    def height(s):
        x=add(b['U'],mul(s,b['Delta']))
        h=H-x[0]
        return x[1]+(1-h*h).root()
    # The upper bound is decreasing on (0,B_c).
    lt(0,coef,'budget coefficient')
    lt(0,F,'vertical')
    lt(0,slope,'budget slope')
    lt(0,s0,'slice')
    lt(s0,b['Bc'],'slice')
    dd=height(s0)+b['a']
    db=(budget+F*dd)/coef
    price=budget+px*s0+F*dd-coef*(b['D1']-height(b['Bc']-s0*b['dc']))
    lt(price,0,'chord cap')
    return dd,db,price


def direct(d,t=O,s0=iv('.21')):
    b=d['b']
    # nu in [0,theta0] or nu=0; use B,A,F at h=gamma-nu.
    lt(t,b['t'],'relative angle')
    c,s=unit(span(0,t))
    A1,B1,F1=[turn((c,-s),z) for z in (b['A1'],b['B'],b['F1'])]
    deriv=det(b['B'],b['P'])+det(b['F1'],b['Z'])-det(b['A1'],b['Y'])
    gap=H+(b['gap']-H)*c-deriv*s
    lt(0,gap,'loss')
    lt(gap,'.000168','loss')
    lam,mu=det(B1,b['p2'])/b['den'],det(b['p1'],B1)/b['den']
    lt(0,lam,'lambda')
    lt(0,mu,'mu')
    p2j=dot(b['p2'],j)
    coef=b['C']*dot(A1,J(b['n']))+mu*p2j
    lt(0,dot(A1,b['n']),'A n')
    lt(0,dot(A1,J(b['n'])),'A normal')
    px=lam*dot(b['p1'],b['Delta'])
    slope=-px-F1[1]*b['f0']+coef*b['f1']*b['dc']
    dd,db,cost=cap(b,F1[1],px,slope,coef,gap,s0)
    lt(dd,'.00145','near d')
    lt(db,'.00096','near b')
    a0=dot(A1,b['Y'])-H
    f0=dot(F1,b['Z'])+H
    off=a0,(H*a0-f0)/r
    ra=gap+F1[1]*dd-mu*p2j*db
    rf=gap+F1[1]*dd
    shift=norm((ra,(rf+H*ra)/r)).root()
    def pose(z):
        return add((-dot(A1,z),det(A1,z)),off)
    B0=dot(j,pose(b['P']))
    Br=(2*gap/lam).root()+s0*norm(b['Delta']).root()+shift
    C0=dot(k,pose(b['Z']))
    Cr=(2*gap).root()+dd+shift
    D0=pose(b['Y'])[1]-(2*gap).root()-shift-gap/dot(A1,b['n'])
    lt('.05',B0-Br,'reflected b lower')
    lt(B0+Br,'.108','reflected b upper')
    lt('-.115',C0-Cr,'reflected c lower')
    lt(C0+Cr,'-.05','reflected c upper')
    lt('-.03',D0,'reflected d')
    checkq=dot(b['q'],pose(b['Nd']))-db-shift-H
    lt('.01',checkq,'reflected E')
    out=dict(gap=gap,cap=cost,shift=shift,db=db,dd=dd,
             b=span(B0-Br,B0+Br),c=span(C0-Cr,C0+Cr),d_min=D0,
             q_min=checkq,slope=slope)
    if t.h:
        return out
    # Fourth root or mirrored C. Here h=gamma exactly.
    x=add(b['U'],mul(span(0,s0),b['Delta']))
    p=b['p']
    center=sub(mul(p[1],J(A1)),mul(p[0],A1))
    w0=mul(-1,turn(d['xi'],W))
    meet(w0[0],center[0],'pull x')
    meet(w0[1],center[1],'pull y')
    cut=x[0]+H+(x[1]+b['a'])*d['xi'][1]+dot(p,off)+shift
    lt(cut,0,'reflected C')
    c0,s1=d['xi']
    hi_c=x[1]+b['a']+(x[0]+H+H*(1-c0))/s1
    lt(hi_c,'.012','c')
    c,s=d['tau']
    y=turn(d['tau'],W)
    co=-dot(y,p)
    si=dot(y,J(p))
    lt(0,co,'F cos')
    lt(0,si,'F sin')
    fslack=b['a']-(-2*p[1]*dd).root()
    v0=x[0]+H
    Du=2*((H*c-r*s)*v0+s*2*b['E'])
    anchor=v0*c+(x[1]-b['D1'])*s-Du+co*H+si*fslack-H
    lt(0,anchor,'tau witness')
    return dict(**out,cut=cut,anchor=anchor,hi_c=hi_c)


def critical(d,h=HM,ratio=iv('2.1'),eps=TILT):
    b=d['b']
    A1,B1,F1=b['A1'],b['B'],b['F1']
    n,R=b['n'],b['Nd']
    lt(0,h,'H positive')
    lt(h,'.000026','H size')
    S=H+h-dot(n,R)
    R0=(1-S*S).root()
    lt(0,R0,'Q denominator')
    J0=S/R0
    Q=dot(J(n),R)-R0
    C0=J0*dot(n,j)-dot(J(n),j)
    Y=add(mul(H+h,n),mul(Q,J(n)))
    lt('14',J0,'Q tangent')
    lt('5.94',C0,'Q price')
    lt(0,Q-J0*h,'Q floor')
    lt(b['f0'],ratio*b['f1']*b['dc'],'payment ratio')
    te=eps/(2*r)
    slope=sub(B1,mul(eps,J(B1)))
    lam,mu=det(slope,b['p2'])/b['den'],det(b['p1'],slope)/b['den']
    lt(0,lam,'tilt lambda')
    lt(0,mu,'tilt mu')
    px=lam*dot(b['p1'],b['Delta'])
    Ceps=(1-te)*C0*dot(A1,J(n))+mu*dot(b['p2'],j)
    Heps=(1-te)*(dot(A1,n)+J0*dot(A1,J(n)))
    M=-px-(1+te)*F1[1]*b['f0']+Ceps*b['f1']*b['dc']
    lt(0,Ceps,'tilt coefficient')
    lt(0,Heps,'tilt debit')
    lt(0,M,'tilt slope')
    # The exact equality is supplied by the critical root, not by meeting 0.
    meet(dot(slope,b['P'])-(1-te)*dot(A1,Y)+(1+te)*dot(F1,b['Z'])
         +H-eps*r/3,0,'tilt identity')

    def chi(y):
        t=H+dot(W,y)
        lt(0,t,'chi sign')
        v=(1-t*t).root()
        lt(0,v,'chi denominator')
        g=add(k,mul(t/v,W))
        gn,gj=dot(n,g),dot(J(n),g)
        lt(0,gn,'chi n')
        lt(0,gj,'chi Jn')
        return dot(k,y)-v,gn,gj,t/v
    lower=chi(b['Y'])[0]
    lt('-.079',lower,'c lower')
    c,gn,gj,tan=chi(Y)
    KH=gn+gj*J0
    Kb=gj*C0
    lt(KH,'16.2','height loss')
    lt('5.27',Kb,'contact price')
    return dict(M=M,Heps=Heps,Ceps=Ceps,Q=Q,J0=J0,C0=C0,c=c,
                lower=lower,KH=KH,Kb=Kb,tan=tan,ratio=ratio)


def endpoint(d,t=T,h=HM,be=iv('.006'),ratio=iv('2.1'),speed=H,eps=TILT):
    b=d['b']
    g=critical(d,h,ratio,eps)
    a,q,D1=b['a'],b['q'],b['D1']
    Q,J0,C0,c,KH,Kb,tan=[g[k] for k in ('Q','J0','C0','c','KH','Kb','tan')]
    U,V=q[0]+q[1]/(2*r),q[1]/r
    te=eps/(2*r)
    lt(0,speed,'decrease')
    z=span(t-speed*h,t)
    lt(0,z,'short')
    lt(z,'.001','short')
    C,S=unit(z)
    lt('.000526',S,'sine floor')
    lt(S,'.000553','sine ceiling')
    lt(0,be,'beta')
    lt(0,C-be*S-J0*(S+be*C),'n cone')
    lt(0,C-tan*S,'w cone')
    D=(1+z*z)*(1+z*z)
    Cp,Sp=-4*z/D,2*(1-z*z)/D
    Aeq=Q+U*c+V*a
    Beq=(1+U-V)/2
    At=-a-D1-c+eps*(H+(c-a)/(2*r))
    Bt=H+eps*(D1+1/(2*r))
    C1,S1=unit(t)
    meet(h*C1-Aeq*S1-Beq*(1-C1),0,'E equality')
    meet((1+eps*eps).root()-1-eps*(D1+r/3)+At*S1+Bt*(1-C1),0,'T equality')
    derivE=(h+Beq)*Cp-Aeq*Sp
    derivT=At*Sp-Bt*Cp
    lt(mag(derivE),'.10','dE')
    lt('.14',derivT,'dT')
    EH=C-S*(J0+U*KH)
    EY=C0+U*Kb-ratio*V
    TH=(1-te)*S*KH
    TY=(1-te)*Kb-1-eps*C/S-ratio*(1+te)
    lt('.98',EH,'E slack')
    lt(0,EY,'E saving')
    lt(TH,'.009','T slack')
    lt(0,TY,'T saving')
    lt(speed*mag(derivE),EH,'E speed')
    lt(TH,speed*derivT,'T speed')
    return dict(C=C,S=S,dE=derivE,dT=derivT,EH=EH,EY=EY,TH=TH,TY=TY)


def flip(d,t=T-HM/2,eps=TILT):
    b=d['b']
    a,p,q=b['a'],b['p'],b['q']
    Hm=iv('.000026')
    hi=-a+iv('.00145')
    Q=iv('.06045')
    e=eps/(2*r)
    c,s=unit(t)
    lt(0,t,'short')
    lt(t,'.001','short')
    U,V0=q[0]+q[1]/(2*r),q[1]/r
    Z=U-V0
    meet(p[0]+p[1]/(2*r),V0,'D')
    meet(-p[1]/r,Z,'Z')
    lt(0,U,'U')
    lt(0,V0,'V')
    lt(0,Z,'Z')
    lt(e,1,'e')
    # The interval up to gamma.
    tg=b['t']
    cg,sg=unit(tg)
    lt(t,tg,'S_f range')
    lt(2*tg,'.106','angle')
    slope=Q-U*b['D1']-Z*a
    energy=Hm-s*(slope-(1+U+Z)*tg/2)
    lt(energy,0,'root E')
    # p term at the actual -p contact, then p.T.
    extra=iv('.00145')
    tangent=a-(-2*p[1]*extra).root()
    lt('.088',tangent,'C slope')
    psi=p[0],-p[1]
    sigma=turn((r,H),p)
    end=turn(unit(tg),turn(sigma,sigma))
    lt(0,end[0],'C angle')
    lt(0,end[1],'C angle')
    lt(H*end[1],tangent*(1+end[0]),'C disk')
    Cpay=V0*a+U*hi+(U+V0)*tg/2
    lt(Cpay,0,'C shift')
    # Contact changes, separate real positions and angular derivatives.
    fw=iv('.079')*sg+H*(1-cg)
    fu=a*sg+H*(1-cg)
    shift=(fw*fw+(fu+fw/2)*(fu+fw/2)/(r*r)).root()
    lt(shift,'.03','shift')
    change=2*tg/(2*r)+shift
    lt(iv('.012')+change,'.109','d after')
    lt(b['D1']+change,0,'b after')
    lt(a+change,'.22','b lower')
    lt(eps*eps/2,eps*(r/3-iv('.22')),'root tilt')
    co,si=turn(unit(-tg),psi)
    lt(0,si,'contact c')
    lt(0,co,'contact c')
    cpay=extra*co/si+(2*a+hi+3*tg/2)/(2*r)
    lt(cpay,H,'contact c')
    # Extra E rows on the whole 108 and 113 ranges.
    debit=sg/2-Q*cg+shift+iv('.006')/2
    lt(debit,a-iv('.00515'),'extra E')
    lt(iv('.03'),r/3-a,'basic')
    return dict(root_E=energy,Cshift=Cpay,Jp=tangent,
                change=change,shift=shift,c=cpay,T=debit)


def main():
    d=geometry()
    values={}
    for prefix,body in [('angle',roots(d)),('direct',direct(d)),
                        ('late',direct(d,t=T)),('critical',critical(d)),
                        ('endpoint',endpoint(d)),('flip',flip(d))]:
        for key,x in body.items():
            values[prefix+' '+key]=x.rep()
    rejects=[]
    for label,fn in [
        ('gap',lambda:geometry(e=iv('.000296'))),
        ('positive gap',lambda:geometry(e=iv('.000279'))),
        ('mesh',lambda:roots(d,n=True)),
        ('mesh',lambda:roots(d,n=0)),
        ('contact u',lambda:roots(d,n=1)),
        ('relative angle',lambda:direct(d,t=G)),
        ('slice',lambda:direct(d,s0=O)),
        ('chord cap',lambda:direct(d,s0=iv('.19'))),
        ('H positive',lambda:critical(d,h=O)),
        ('H size',lambda:critical(d,h=iv('.000026'))),
        ('payment ratio',lambda:critical(d,ratio=iv('2.07'))),
        ('tilt identity',lambda:critical(d,eps=TILT*iv('.99'))),
        ('short',lambda:flip(d,t=O)),
        ('decrease',lambda:endpoint(d,speed=O)),
        ('n cone',lambda:endpoint(d,be=iv('.08'))),
        ('T saving',lambda:endpoint(d,ratio=iv(4))),
        ('T speed',lambda:endpoint(d,speed=iv('.02'))),
    ]:
        try:
            fn()
        except ValueError as ex:
            if str(ex)!=label:
                raise ValueError('wrong refusal '+label+' got '+str(ex)) from None
            rejects.append(label)
        else:
            raise ValueError('missed refusal '+label)
    return dict(status='PASS',a=A.rep(),inset=E.rep(),gamma_half=G.rep(),
                H=HM.rep(),short_half=T.rep(),cells=36,fields=len(values),
                full=dict(values=values),rejected=rejects)


if __name__=='__main__':
    print(json.dumps(main(),sort_keys=True))
