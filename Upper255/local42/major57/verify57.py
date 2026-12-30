"""Paired arcs at a fixed step, signed speed and joint recentering."""
from pathlib import Path
import sys
import json
from fractions import Fraction as F
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'top44'))
from top44 import (iv,span,r,half,add,sub,mul,dot,det,norm,rot,turn,sy,mirror,
                   N,L,D,Dprime,u,v,w,j,k,inside,middle,require,zero,sq,I,chart)
sys.path.insert(0,str(Path(__file__).resolve().parent))
from centre57 import verify as cone

def verify(step='3e-5',charge='.83',tail='.0085',cells='32'):
    e=F(step)
    xi=F(charge); cells=int(cells)
    vl=F(tail)
    require(0<e<=F('1e-4') and 0<cells<=512 and 512%cells==0,'step domain')
    require(F('.008')<=vl<=F('.018'),'tail domain')
    require(cone(step,charge)['status']=='PASS','central geometry')

    eps=iv(e)
    S=middle()
    checks={}
    def test(key,x,l,h):
        require(key not in checks,'duplicate')
        inside(x,l,h,key)
        checks[key]=x.rep()
    a,n,T,R,U,h,g=(S[name] for name in ('a','n','T','R','U','h','g'))
    p,q,b0,c0,bt=(S[name] for name in ('p','q','b','c','bt'))
    d0=D(c0); D0=D(a); t=rot(n); A=sy(turn(v,q)); gamma=-p[1]
    H=(r/3-a)/(r/3+a)
    A2=3*a/r/(2*a-D0)+(H-1)/r
    GT=A2*dot(n,k)
    ratio=S['ratio']
    eta0=(r/3-b0)/(r/3+a)
    GU=(-S['rows']['Y_U'][1]*eta0-ratio*g*GT/(g+h)-S['lam']*iv(xi))/(1+ratio*h/(g+h))
    GR=(g*GT+h*GU)/(g+h)
    slope=(GT-GU)/(h+g)


    test('gamma_d',D(iv('.1404')),'.1274','.12743')
    test('VP_c',D0-11*eps,'.1413','.1425')
    test('A_gamma',d0+iv('.025')-(iv('.000009')+2*eps)/iv('.05'),'.162','.168')
    test('A_chord',iv('.52703')-iv('.529')*25*eps/iv('.137'),'.517','.528')
    test('A_tail',dot(A,S['Pl'])+dot(A,k)*(iv(vl)/2-11*eps),'.5013','.505')
    test('A_pitch',gamma,'.46','.472')
    test('c_before_motion',D(iv('.1248')),'.142','.143')
    test('G_bound',GT+21*(iv('1.16')+24*eps),24,25)
    test('R_time',g,'.041','.042')
    test('TU_span',g+h,'.051','.053')
    test('mirror_C',gamma*(iv('.12745')-a),'.001','.0011')
    test('delta_min',b0-iv('.015')+a-D0,'.0047','.005')
    test('eta_max',(r/3-b0+iv('.015'))/(r/3+a),'.644','.645')
    test('delta_max',a+iv('.1404')-iv('.12745'),'.138','.139')
    test('eta_min',H,'.394','.395')
    test('origin_angle',eta0/(b0+c0-d0),29,30)
    test('bt_lower',S['bt'],'.061','.062')
    test('Delta_origin',b0+c0-d0,'.0204','.021')
    test('Delta_T',bt+a-D0,'.044','.045')
    test('extension_length',g-h*iv(364)/512,'.033','.035')
    test('slope_refined',slope,'19.8','20.4')
    test('Jprime_upper',iv('20.4')/(iv('2.2')*iv('.12')),77,81)
    test('Jprime_floor',19/(iv('2.7')*iv('.14'))-iv('.5')*43,28,29)
    z=add(R,mul(iv('.0068'),t))
    test('chi_left',dot(k,z)-(1-sq(half+dot(w,z))).root(),'.12646','.1265')
    test('beta_left',dot(j,z)-(1-sq(half+dot(v,z))).root()-b0+iv('.015'),0,'.0003')
    test('D_left',D(iv('.12646')),'.1413','.14134')
    test('gain_left',iv('.11')-21*iv('.0032')-230*eps,'.019','.043')
    test('A2',A2,'3.31','3.32')
    test('J_deduction',(sq(iv('20.4'))/iv('1.92')-iv('19.8')*iv('.99')*iv('2.025'))/
         (iv('.12')-iv('20.4')*eps),1450,1520)
    test('J_deduction_tail',(sq(iv('20.4'))/2-iv('19.8')*iv('.99')*A2)/
         (iv('.1372')-iv('20.4')*eps),1000,1100)
    test('J_deduction_global',iv('230')/iv('.116'),1900,2000)
    vals={}
    def keep(**kw):
        for key,val in kw.items():
            vals.setdefault(key,[]).append(val)
    for i in range(-364,0):
        s=span(F(i,512),F(i+1,512))
        x=add(R,mul(-s*h,t))
        B=dot(j,x)-(1-sq(half+dot(v,x))).root()
        C=dot(k,x)-(1-sq(half+dot(w,x))).root()
        mb=sub(x,N(B))
        mc=sub(x,L(C))
        pb=dot(mb,j)
        pc=dot(mc,k)
        B1=dot(mb,t)/pb
        C1=dot(mc,t)/pc
        B2=sq(dot(v,t))/(pb*pb*pb)
        C2=sq(dot(w,t))/(pc*pc*pc)
        Cp=C1/B1
        Cpp=(C2-Cp*B2)/sq(B1)
        ax=pc*det(mb,n)/det(mb,mc)
        inv1=((dot(n,w)*dot(t,w)/(pc*pc*pc)-Cp*dot(n,v)*dot(t,v)/(pb*pb*pb))/B1
              -Cpp*dot(mb,n)/pb)
        G=GR+s*h*slope
        Jprime=G*inv1-slope/B1/ax
        keep(Jprime=Jprime,G=G,B=B,C=C,pb=pb,pc=pc,beta_slope=B1,Cp=Cp,Cpp=Cpp,ax=ax,Wc=ax/pc)
        if i==-364:
            test('extension',b0-iv('.015')-B,'.00015','.00023')
    
    ranges=dict(B=('.021','.037'),C=('.125','.1266'),pb=('.23','.29'),pc=('.119','.14'),
                beta_slope=('-2.7','-2.06'),Cp=('-.074','-.03'),Cpp=('1.98','3.1'),
                ax=('.116','.14'),Wc=('.96','1.1'),G=('.11','.26'),Jprime=(60,81))
    require(set(vals)==set(ranges),'extension labels')
    for key,vs in vals.items():
        test(key,I(min(x.l for x in vs),max(x.h for x in vs)),*ranges[key])
    test('omega_floor',iv('2.8')*iv('.139')+eps*(iv('.751')*sq(iv('2.8'))+
                       iv('.87')*iv('2.8')+3),'.389','.394')
    test('omega_cap',iv('.751')*900+iv('.87')*30+3,'704.9','705.1')
    test('min_inward_v',H-705*eps,'.32','.395')
    test('min_inward_v_cap',iv('.0047')*30,'.14','.15')
    test('V_norm',30*(sq(iv('.1404'))+sq((2*D0-a)/(2*r))).root(),4,6)
    test('support_rotation',iv('.25')+r/3*30*eps/6,'.249','.25015')
    test('recentering',iv('.5003')*900,450,451)
    test('linear_defect',(iv('.58')/2+iv('.5003'))*900,710,720)
    test('displacement',6+iv('.58')*30+451*eps,23,24)
    test('v_tilt',1/(a+r/3),'2.4','2.42')
    test('v_tangent',half-(a+iv('.12745'))/(2*r),'.35','.355')
    test('v_quad',iv('.25015')+iv('.5003')+iv('2.42')*iv('.7903')*eps,'.75','.751')
    test('v_slope',iv('2.42')*iv('.355'),'.85','.87')
    test('v_constant',sq(iv('2.42'))/2,'2.9','3')
    test('v_gain',iv('.14')-720*eps,'.06','.15')

    test('GI_slope',sub(L(D0),(-half,a))[1],'-.49','-.47')
    test('GI_gain',iv('.47')*iv('1.4')-720*eps,'.58','.66')
    test('right_margin',a+b0-iv('.015')-iv('.04')-24*eps,'.10','.11')
    test('left_contact_min',a-(24+30)*eps,'.119','.126')
    test('UT_gain',iv('1.4')*iv('.051')-iv('2.4')*(iv('.021')*iv('.051')+50*eps),'.05','.07')
    test('tau_motion',(iv('.015')+iv('2.4')*50*eps)/iv('1.4'),'.010','.020')
    test('G_gain',19*(iv('.051')-iv('.020')-24*eps),'.54','.60')
    test('B_upper',b0+17*eps,'.036','.039')
    test('M_min',half+(2*a-D0)/(2*r),'.56','.57')
    test('M_max',half+(iv('.2808')-iv('.12745'))/(2*r),'.58','.59')
    test('flat_tangent',iv('.56')-iv('.7903')*30*eps,'.557','.561')
    test('flat_large_B',(r/3-iv('.049'))/((a+r/3)*(iv('.049')+a-D0)),18,'18.2')
    test('flat_small_B_gap',iv('.8')*iv('.45')*sq(iv('.061')-iv('.049')),
         '.0000518','.0000519')
    test('flat_large_B_contact',iv('.443')*iv('18.2'),'8','8.07')
    test('flat_margin',sq(iv('.443')*30)/2,88,89)
    test('w_radial',iv('.25015')*(1+iv('1.733')*iv('.075')),'.28','.283')
    test('rot_radial',(half-26*eps)*(half-sq(30*eps)/24)-iv('.58')*5*eps,'.248','.251')
    test('M_shift_gamma',iv('.36')-iv('.645')*iv('.075')/r,'.30','.31')
    test('M_shift_tail',iv('2')-iv('.645')/r,'1.2','1.3')
    test('ratio_A',iv('2.1')+iv('1.75')/iv('.96'),'3.9','4')
    test('positive_A',iv('1.24')/iv('.0204'),60,61)
    test('gamma_mix_pos',eps*4*61/iv('.049'),0,'.50')
    test('tail_mix',eps*4*iv('8.4')/(iv('.044')*iv('.94')),0,'.09')
    test('normal_coeff',iv('.994')-(30+61*iv('2.3'))*eps,'.976','1')
    test('tail_absorption',iv('.56')*iv(vl)-iv('.54')*60*eps,'.001','.011')
    test('gamma_negative',iv('.916')*(iv('6.2')+iv('2.4'))*iv('12'),90,100)
    test('tail_negative',iv('.56')*(iv('6.2')+iv('2.4'))*iv('.86')-iv('.041')*81,'.8','.9')
    test('L_small_B',((r/3-iv('.062'))/(a+r/3)-705*eps)/iv('.075'),'6.2','7.4')
    require(F('.994')-30*e>F('.99') and
            F('.035')+1/F('1.98')<F('.541') and
            F('.56')*vl>F('.541')*60*e and
            F('.56')*F('.05')-F('.0043')>F('.541')*60*e,
            'high-speed cases')
    low=flat_price(S,eps,vl)
    tables={}
    for label,tail_arc in [('Gamma',False),('VP',True)]:
        tables[label]=arc_bounds(S,tail_arc,eps,vl,GR,slope,cells)
    return dict(status='PASS',step=str(e),charge=str(xi),tail=str(vl),bins=cells,
                low_VP=low,arcs=tables,checks=checks)

def flat_price(S,eps,vl):
    # Each grid split gives a valid common upper bound.
    a=S['a']; bt=S['bt']; D0=D(a)
    bound=iv('.443')*30
    for j0 in range(37,61):
        y=iv(j0)/1000
        gap=iv('.8')*iv('.45')*sq(bt-y)
        t1=iv('.443')*(r/3-y)/(r/3+a)/(y+a-D0)
        t2=iv('.443')*30-gap/eps
        top=max(t1.h,t2.h)
        if top<bound.h:bound=I(top,top)
    return ceil_price(sq(bound)/2)

def ceil_price(x):
    unit=iv(1).l
    return x.h//unit+1
def arc_bounds(S,tail,eps,vl,GR,slope,bins,count=512):
    """Two signed cases and speed of the parametrized curve on bins intervals."""
    a=S['a']
    t=rot(S['n'])
    rows=[[] for i in range(bins)]
    z0=mirror(S['U'])
    n0=mul(2,(z0[0],z0[1]-S['b']-S['c']))
    nS=mirror(n0)
    xi1=1/(r/3+a)
    eta2=iv('.91')
    min_G=iv('.1');min_M=iv(1)
    for i in range(count):
        f=chart(S,span(F(i,count),F(i+1,count)),tail)
        s,C,d=f['tx'][1],f['ty'][0],-f['ty'][2]
        x,y=f['x'],f['y']
        if not tail:
            # Mean value bounds on s, C, c_s and y, from the same raw cell.
            xr=sub(x,N(s));yr=sub(x,L(C))
            raw=mul(1,sub(S['T'],S['R']))
            sb=(dot(xr,raw)/dot(xr,j)).ab()
            sc=(dot(yr,raw)/dot(yr,k)).ab()
            sd=Dprime(C).ab()*sc
            f0=chart(S,iv(F(2*i+1,2*count)),False)
            par=span(-F(1,2*count),F(1,2*count))
            s=f0['tx'][1]+sb*par
            C=f0['ty'][0]+sc*par
            d=-f0['ty'][2]+sd*par
            y=add(f0['y'],(par*f['sy'],par*f['sy']))
        mb,mc=sub(y,N(-s)),sub(y,L(d))
        pb,pc=dot(mb,j),dot(mc,k)
        gb=mul(1/pb,mb)
        rs=-Dprime(d)
        if tail:
            C1=iv(0)
            ell=I(max(0,pc.l),pc.h)
            lam=iv(0)
        else:
            xb,xc=sub(x,N(s)),sub(x,L(C))
            bp=dot(xb,t)/dot(xb,j)
            cp=dot(xc,t)/dot(xc,k)
            C1=cp/bp
            R=-C1/rs*pc/pb
            W=1/(1+2*R*dot(mb,mc)+R*R).root()
            ell=(pc+R*dot(mb,k))*W
            lam=-R*W*det(mb,mc)
        H=(half+(2*C-d)/(2*r))*ell+lam
        eta=(r/3-s)/(r/3+a)
        Delta=s+C-d
        om=eta/Delta
        F0=H*om
        K=H/(r/3+a)+F0
        g=dot(gb,k)
        gt=-dot(gb,rot(mc))
        # Recheck the PAIR50 constants used in the two cases on this grid.
        inside(g,'1','1.75','G_b.k')
        inside(gt,'1','1.59','tangent')
        inside(dot(gb,mc),'1','2.3','normal')
        inside(rs,'.96','1.06','-Dprime')
        if tail:
            inside(ell,'-.0001','.054','VP ell')
            inside(1/rs,'.94','1','VP alpha/ell')
            h0=half+(2*C-d)/(2*r)
            inside(h0,'.56','.57','VP H/ell')
            inside(om*h0,'2','7.1','VP F0/ell')
            inside((om+1/(r/3+a))*h0,'3.4','8.4','VP K/ell')
        else:
            alpha=W*pc/rs
            inside(W,'.994','1.001','Gamma W')
            inside(ell,'.05','.075','Gamma ell')
            inside(alpha,'.049','.067','Gamma alpha')
            inside(F0,'.36','1.15','Gamma F0')
            inside(K,'.43','1.24','Gamma K')
            inside(F0/alpha,'7','17.6','Gamma F0/alpha')
        require(Delta.l>0,(i,tail,Delta.rep()))

        if tail:
            alpha=ell/rs
            inside((s-S['b']+iv('.015'))/Delta,'.86','1','tail separation')
        else:
            # Uniform pre-move failure tests, including the b<=bL exclusion.
            inside(H/(alpha*Delta),12,30,'negative u coefficient')
            inside(C1,'-.04','.0005','Cprime')
            ax=dot(xc,k)*det(xb,S['n'])/det(xb,xc)
            inside(ax,'.12','.14','alpha_x')
            inside(ax/dot(xc,k),'.96','1.02','W_X')
            J0=(GR+slope*dot(t,sub(S['R'],x)))/ax
            loss=F0+alpha*J0
            inside(loss,'.4','1.3','arc loss')
            m=add(mul(W,mc),mul(W*R,mb))
            defect=sq(lam)/(1+dot(m,mc))
            floor=iv(1400 if 8*i<count else 0)
            cmin=d-(defect+eps*(loss-floor*eps))/ell
            inside(cmin,'.1404','.1425','cmin')
            min_M=I(min(min_M.l,cmin.l),min(min_M.h,cmin.h))
            # m.weak failure and c<=.14134 imply |z-L(c)-m|<=radius.
            rad=2*(defect+(iv('.14134')-d)*ell+eps*loss)
            if rad.h>=0:
                excess=I(max(1,rad.h),max(1,rad.h)).root()+lam.ab()+d-iv('.1404')
                inside(dot(nS,m),'.99','1.01','positive coefficient')
                witness=(dot(nS,sub(y,S['U']))-eps*loss-
                         dot(nS,rot(m)).ab()*excess+iv('.0986')*iv('.015')+
                         iv('.104')*(iv('.1404')-S['d']))
                inside(witness,'.0004','.003','gX lower')
                min_G=I(min(min_G.l,witness.l),min(min_G.h,witness.h))
        if tail and ell.h<iv(vl).l:
            rows[i*bins//count].append((iv(0),iv(0),iv(0),f['sy']))
            continue
        # For L<Lambda the combined Q and C polynomial has this upper
        # coefficient. The arithmetic below uses this SAME chosen upper
        # coefficient for both the value and its speed-dependence.
        ran=H/Delta
        P=(1+1/rs)*ran-(1+half/rs)*ell/r
        inside(P,'0','4','P')
        k2=((ell/r-ran).ab()+((1-sq(ell)).root()+ell/(2*r)-ran).ab())*iv('.25015')
        k2+=(iv('.25015')+iv('2.42')*iv('.7903')*eps)*ran-iv('.248')
        k2=I(max(k2.h,iv('.035').h),max(k2.h,iv('.035').h))
        def poly(beta,z,pen,den='1.95'):
            bgt=beta*gt
            Q2=k2+1/iv(den)
            Q1=iv('.87')*ran+iv('3.32')*P+2*bgt/iv(den)
            Q0=3*ran+iv('3.32')*beta*g/rs+sq(bgt)/iv(den)+pen*alpha
            return Q2*sq(z)+Q1*z+Q0,Q2*(z+iv('2.8'))+Q1
        nonpos=poly(iv(0),om,2000,'1.98')[0]
        cap=iv('.541')*sq(om)+(2000+iv(81**2)/iv('1.8'))*alpha
        # In the positive case choose beta=j/16 of the zero-residual value.
        den=Delta*(1-C1*g/rs)
        num=K+C1*eta*P
        bb=poly(iv(0),om,0)[1]
        shift=eps*(eta2*om+xi1)
        avail=num-shift*bb
        if avail.h<=0:
            beta0=iv(0)
        else:
            beta0=I(max(0,avail.l),avail.h)/(den+shift*2*gt/iv('1.95'))
        inside(beta0,'-0.00001','61','beta cap')
        if tail:inside(beta0/ell,'-0.00001','191','beta relative cap')
        options=[]
        for j0 in range(6,17):
            beta=beta0*j0/16
            value,gain=poly(beta,om,1100 if tail else 1520)
            W0=num-gain*shift
            if W0.h>0:
                root1=I(W0.h,W0.h).root()
                lo=(beta*den).l
                root2=I(lo,lo).root() if lo>0 else iv(0)
                diff=root1-root2
                if diff.h>0:value+=sq(I(diff.h,diff.h))/(eta2*eps)
            options.append(value.h)
        pos=I(min(options),min(options))
        if not tail and 8*i<count and pos.h<iv(1400).h:
            pos=iv(1400)
        rows[i*bins//count].append((pos,nonpos,cap,f['sy']))
    def top(xs):
        val=max(x.h for x in xs)
        return I(val,val)
    prices=[]; details=[]; area=iv(0)
    for row in rows:
        b,c,h,s=map(top,zip(*row))
        price=ceil_price(top((b,c,h)))
        prices.append(price)
        details.append([ceil_price(x) for x in (b,c,h)])
        area+=s*price/bins
    return dict(prices=prices,by_case=details,total_upper=area.rep()[1],
                min_initial_c=min_M.rep()[0],min_gX=min_G.rep()[0])

if __name__=='__main__':
    print(json.dumps(verify(*sys.argv[1:]),indent=2))

