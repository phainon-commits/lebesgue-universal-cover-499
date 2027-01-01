"""Check each support against the geometric construction and check the polygon directly.

No reliance on a polar-hull generator, its sorting or its decisions to discard a line.
"""
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
import os,sys,json,hashlib
H=Path(__file__).resolve().parent
sys.path.insert(0,str(H.parent/'prec28'/'base'))
from local import S,O,I,iv,sq,var,r,u,v,w,j,k,half,rot,turn,mirror,dot,det,add,mul,sub,meet,norm,N,L,D,h_of,top,lower
from vary_roots import region
FIX='.125310885334202342200325408937543146313652273124842738957858'
PLAN=dict(step='.00001',kappa='.00002',angle='.0215',xi='.75',slope='350',top='7',cutoff='.0055',lip='0',
          pads={'-v':26,'C':13,'GIc':13,'PrI':50,'IT':0,'TU':210,'low':120},
          gamma=[9000,5850,3950,2750,1950,1420,1050,780],
          tail=[570,320,245,190,150,110,75,45])
def stop():
    flag=os.getenv('RESEARCH_GUARD_STOP_FILE')
    if flag and Path(flag).exists():raise SystemExit(75)
def need(ok,*why):
    if not ok:raise ValueError(why)
def no_dups(pairs):
    d=dict(pairs)
    need(len(d)==len(pairs),'duplicate JSON key')
    return d
def signneg(x):return -x[0],-x[1]
def strip(t,a,b):return dot(t,a)-(1-sq(half+dot(t,b))).root()
def unit(x):return mul(norm(x).root().inv(),x)
def outside_max(*x):return I(max(t.l for t in x),max(t.h for t in x))
def eq0(a,name):need(a.l<=0<=a.h,'inconsistent identity',name,a.rep())
def geo(P):
    a=iv(F(FIX))
    b,c,eps=region(a,radii=[iv('1e-29')]*3,steps=6)['x']
    _,_,_,R,U,Q,T,_=top(h_of(a,b,c),b,c)
    _,Ye,Te,Z,Zb,p,q=lower(a,eps)
    ka,e,shift,fee,lim,cap,cut,lip=map(lambda t:iv(P[t]),
           ('kappa','step','angle','xi','slope','top','cutoff','lip'))
    pads=P['pads']
    need((half+ka*e).h<iv('.51').l and all(pads.get(i,0)==0 for i in ('+u','-u','+w','-w')),'box')
    n=sub(T,Q)
    # Recover the slope using independent partial derivatives in the two circle equations.
    B,C=var(b,0),var(c,1)
    X0=meet(N(B),L(C))
    Y0=meet(N(-B),L(D(C)))
    nx=dot(n,X0);ny=dot(n,Y0)
    su=mirror(Y0)
    critical=half*half-sq(su[0])-sq(su[1]-B-C)
    eq0(critical.v,'contact')
    qstar=-nx.d[0]/nx.d[1]
    lam=-(ny.d[0]+qstar*ny.d[1])/(critical.d[0]+qstar*critical.d[1])
    ratio=(-ny.d[1]-lam*critical.d[1])/nx.d[1]
    need(lam.l>0 and ratio.l>0,'coefficient signs')
    nme=signneg(rot(unit(sub(Te,Ye))))
    h,g=norm(sub(R,T)).root(),norm(sub(U,R)).root()
    a0=(r/3-a)/(a+r/3)
    f1=(half+a0)/r-1/(2*a-shift)
    f2=3*a/r/(2*a-D(a))-(1-a0)/r-iv(P['discount'])
    aj=dot(j,(-turn(v,q)[0],turn(v,q)[1]))
    def velocity(z,B,C,dd,m):
        return ((B-r/3)/(a+r/3))/(B+C-dd)*dot(add((C,(C-2*dd)/(2*r)),rot(z)),m)
    GT=dot(n,k)*f2
    # G_R=G_T-g_1 (t dot (R-T)), t dot (R-T)=h.
    sigma=velocity(U,b,c,D(c),n)
    g1=((1+ratio)*GT-sigma+lam*fee)/(h+g+ratio*h)
    eq0(dot(rot(n),sub(R,T))-h,'direction of top chord')
    bt=strip(T,j,v)
    G,Pr=L(D(a)),add(N(a),v)
    Ici=meet(N(a),Q)
    arcs={
        'HUe':(Z,(-half,-a),Ye),
        'TeIe':(Zb,Te,sub(Zb,q)),
        'GIc':((-half,a),G,add((-half,a),p)),
        'PrI':(N(a),Pr,Ici),
        'IT':(Q,Ici,T)}
    for tag,(center,x,y) in arcs.items():
        mx,my=sub(x,center),sub(y,center)
        eq0(norm(mx)-1,tag+' start');eq0(norm(my)-1,tag+' end')
        need(dot(mx,my).l>0 and det(mx,my).l>0,'arc order',tag)
    fixed={'+u':u,'-u':signneg(u),'+w':w,'-w':signneg(w),'+v':v,'E':signneg(q),'C':p}
    def result(m,old,delta=O,cost=0):
        return m,old+e*ka+e*(delta+cost*e)
    def support(tag,i,nsub):
        need(type(i)is int and type(nsub)is int and type(tag)is str,'row tag')
        charge=pads.get(tag,0)
        if tag in fixed or tag in ('-v','UeTe','TU'):
            need(i==0==nsub,'unexpected parameters',tag)
            if tag in fixed:return result(fixed[tag],half,O,charge)
            if tag=='-v':
                return result(signneg(add(v,mul(e/(a+r/3),j))),half,(r/3)/(a+r/3),charge)
            if tag=='UeTe':return result(nme,dot(nme,Te),O,charge)
            tilted=add(n,mul(g1*e,rot(n)))
            return result(tilted,dot(tilted,T),GT,charge)
        if tag=='PrI' and (i,nsub)==(-1,0):
            # Independent solution via tangent half angle.
            # 2e - 2h*2t - (2+e)*2t^2 = 0.
            height=e*(f1-cap/aj)
            t=((sq(height)+e*(2+e)).root()-height)/(2+e)
            m=turn(v,((1-sq(t))/(1+sq(t)),2*t/(1+sq(t))))
            need(det(v,m).l>0 and det(m,sub(Ici,N(a))).l>0,'contact outside arc')
            eq0((1+e)*dot(m,v)-height*dot(m,j)-1,'cap')
        else:
            need(0<=i<=nsub and 1<=nsub<=10000000,'out-of-range arc coordinate')
            t=iv(F(i,nsub))
            if tag in arcs:
                center,X,Y=arcs[tag]
                m=unit(sub(add(mul(1-t,X),mul(t,Y)),center))
        if tag in arcs:
            speed=O
            if tag=='PrI':
                l,s=dot(m,j),dot(m,v)
                speed=outside_max(l*f1-s,-lim*l,(s-1)/e+l*cap/aj)
            if tag=='IT':speed=f2*dot(m,k)
            return result(m,1+dot(m,arcs[tag][0]),speed,charge)
        need(tag in ('Gamma','VP'),'unknown line',tag)
        arr=P['gamma' if tag=='Gamma' else 'tail']
        pad=min(x for k1,x in enumerate(arr) if k1*nsub<=i*len(arr)<=(k1+1)*nsub)
        if tag=='VP':
            B=bt+t*(a-bt)
            d=D(a)
            point=meet(N(-B),G)
            m=sub(point,G)
            l=dot(m,k)
            # D'(a) and the moved circle centre speed.
            z=iv('.75')+r*a
            dc=half-r*z/(1-sq(z)).root()
            omega=(B-r/3)/(a+r/3)/(B+a-d)
            f=l*((half+(2*a-d)/(2*r))*omega+dc*f2)
            if l.h<cut.l:f,pad=lip*l,pad+pads['low']
            elif l.l<cut.h:f=outside_max(f,lip*l+pads['low']*e)
            return result(m,1+dot(m,G),f,pad)
        X=add(T,mul(1-t,sub(R,T)))
        B=strip(X,j,v)
        C=strip(X,k,w)
        mx=sub(X,N(B));lx=sub(X,L(C))
        ax=dot(lx,k)*det(mx,n)/det(mx,lx)
        JB=(GT-g1*dot(rot(n),sub(X,T)))/ax
        d=D(C)
        z=iv('.75')+r*C
        dc=half-r*z/(1-sq(z)).root()
        Bp=dot(mx,sub(T,R))/dot(mx,j)
        Cp=dot(lx,sub(T,R))/dot(lx,k)
        y=meet(N(-B),L(d))
        m1,m2=sub(y,N(-B)),sub(y,L(d))
        need(det(m1,m2).l>0 and ax.l>0 and Bp.l>0,'pair chart orientation')
        # Multiple of -J y'(t) obtained from the two tangent projections.
        m=unit(add(mul(dot(m2,k)*dc*Cp,m1),mul(dot(m1,j)*Bp,m2)))
        # Dot y_C with m using y_C perp m1.
        zeta=det(m1,m)*dot(m2,k)*dc/det(m1,m2)
        f=velocity(y,B,C,d,m)+zeta*JB
        return result(m,dot(m,y),f,pad)
    return support
def cross2(x,y):return x[0]*y[1]-x[1]*y[0]
def cut(m,n):
    x,y,z=m
    a,b,c=n
    w=x*b-y*a
    need(w>0,'adjacent normals must turn left')
    return z*b-y*c,x*c-z*a,w
def cycle(lines):
    def upper(t):return t[1]>0 or (t[1]==0 and t[0]>0)
    need(sum(upper(b) and not upper(a) for a,b in zip(lines,lines[1:]+lines[:1]))==1,'winding')
    for a,b in zip(lines,lines[1:]+lines[:1]):need(cross2(a,b)>0,'nonpositive angular step')
def report_str(n):
    s=str(n*5).zfill(50)
    return s[:-49]+'.'+s[-49:]
def polygon_check(lines):
    cycle(lines)
    vertices=[cut(lines[i-1],m) for i,m in enumerate(lines)]
    cycle(vertices)
    lo=hi=shoelace=0
    for i,(vtx,other) in enumerate(zip(vertices,vertices[1:]+vertices[:1])):
        a,b,c=lines[i];x,y,w0=vtx;u1,v1,w1=other
        need(a*x+b*y==w0*c and a*u1+b*v1==c*w1,'vertex not incident')
        # Twice area via support height times projection along the tangent.
        num=c*(a*(v1*w0-y*w1)-b*(u1*w0-x*w1))
        den=(a*a+b*b)*w0*w1
        need(0<num==cross2(vtx,other)*(a*a+b*b),'triangle identity')
        lo+=num*10**48//den
        hi-=(-num*10**48)//den
        # Trapezoid formula -int y dx on oriented edges, directed up.
        shoelace-=((u1*w0-x*w1)*(y*w1+v1*w0)*10**56)//((w0*w1)**2)
    need(2*lo*10**8<=2*shoelace and shoelace-len(lines)<=hi*10**8,'independent area interval')
    return lo,hi,shoelace
def row_check(get,row):
    m,tag,i,nsub=row
    need(type(m)is list and len(m)==3 and all(type(z)is int for z in m) and m[2]>0,'integer plane')
    (x,y),b=get(tag,i,nsub)
    a,c,d=m
    T=10**26
    # Certify domination over the entire square [-1,1]^2.
    loss=max(a*S-x.l*T,x.h*T-a*S)+max(c*S-y.l*T,y.h*T-c*S)
    margin=d*S-b.h*T-loss
    need(margin>=0,'support cuts old feasible points',tag,i,nsub,margin)
    return margin
def verify(doc,plan,limit,expected=None):
    rows=doc['lines']
    need(doc['version']==1 and doc['grid']==10**26 and doc['area_unit']==2*10**48,'scales')
    need(doc['parameters']==plan and doc['count']==len(rows)>=3 and
         (expected is None or len(rows)==expected),'parameter declaration')
    need(doc['parts']==dict(Counter(x[1]for x in rows)),'part counts')
    get=geo(plan)
    margin=None
    for i,row in enumerate(rows):
        if not i%128:stop()
        a=row_check(get,row)
        if margin is None or a<margin:margin=a
    L,H0,sh=polygon_check([row[0] for row in rows])
    need(doc['lower']==L and doc['upper']==H0 and doc['lowest']==report_str(L)
         and doc['highest']==report_str(H0),'wrong area declaration')
    need(F(H0,2*10**48)<F(limit) and F(sh,2*10**56)<F(limit),'strict threshold')
    return dict(lines=len(rows),support_numerator=margin,support_denominator=10**26*S,
                area=report_str(H0),threshold=limit,trapezoid=sh,trapezoid_unit=2*10**56)
def readpath(f):
    path=(H/f).resolve()
    need(path.parent==H and path.suffix=='.json','relative JSON required')
    raw=path.read_bytes()
    return json.loads(raw,object_pairs_hook=no_dups),hashlib.sha256(raw).hexdigest()
if __name__=='__main__':
    data,h=readpath(sys.argv[1])
    print(json.dumps(verify(data,PLAN,sys.argv[2],int(sys.argv[3]) if len(sys.argv)>3 else None)|
                     dict(hash=h,status='PASS'),sort_keys=True))
