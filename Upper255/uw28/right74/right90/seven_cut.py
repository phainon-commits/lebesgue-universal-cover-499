"""SEVEN132 at enlarged tilt.  Finite witnesses for rejecting old profiles."""
from pathlib import Path
from itertools import combinations
import json
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from adjust import LAST
HERE=Path(__file__).resolve().parents[3]
sys.path.insert(0,str(HERE/'local42/major57/sol74/spin127'))
from hinge130 import (require,E,a,f,r,p,q,gamma,u,v,w,j,R,S,J,dot,lin,step,minus)



ROWS=[
    (150,"0.001794","0.0001222021","0.0126975","0.000124756465","0.000315387866","3.25298","0.5631433","0.5631435","0.99833"),
    (165,"0.001944","0.0001346988","0.0119551","0.000136844572","0.000345864310","3.24546","0.5631412","0.5631414","0.99817"),
    (180,"0.002092","0.0001472391","0.0112298","0.000148875382","0.000376181516","3.23816","0.5631391","0.5631393","0.998"),
    (195,"0.002235","0.0001597822","0.0105367","0.000160862031","0.000406372883","3.23108","0.5631370","0.5631372","0.99785"),
    (210,"0.002376","0.0001723585","0.0098596","0.000172798101","0.000436422249","3.22420","0.5631349","0.5631351","0.99768"),
    (225,"0.002513","0.0001849366","0.0092084","0.000184693897","0.000466355837","3.21752","0.5631328","0.5631330","0.99752"),
    (240,"0.002648","0.0001975391","0.0085723","0.000196544807","0.000496162053","3.21101","0.5631307","0.5631309","0.99735"),
    (255,"0.002779","0.0002101316","0.0079612","0.000208361820","0.000525868835","3.20468","0.5631286","0.5631288","0.9972"),
    (270,"0.002909","0.0002227561","0.0073595","0.000220134769","0.000555450509","3.19850","0.5631264","0.5631266","0.99704"),
    (285,"0.003036","0.0002353779","0.0067770","0.000231874582","0.000584934846","3.19247","0.5631243","0.5631245","0.99685"),
    (300,"0.003161","0.0002480093","0.0062082","0.000243578785","0.000614315661","3.18659","0.5631222","0.5631224","0.99668"),
]

def certify(n,m,B,d,z0,z1,cap,Olo,Ohi,old,span=".156"):
    tau=E("1e-13")
    B,d,m,span,z0,z1,cap,Olo,Ohi = map(E,(B,d,m,span,z0,z1,cap,Olo,Ohi))
    b=a-B
    e=E(n)/10**6
    eps=e/(a+r/3)
    P=(f,d)
    M=S(P)
    A=lin(-f,v,b,j)
    C=S(A)
    Y=lin(1,A,1,minus(q,-m))
    ends=((E(0),Olo),(E(0),Ohi))
    cloud=(P,M,A,C,Y,S(Y))
    unit={(0,1),(2,4),(3,5)}
    def diff(x,y):
        return lin(1,x,-1,y)
    def slack(x,y):
        h=diff(x,y)
        return 1-dot(h,h)
    margins=[]
    for i,k in combinations(range(6),2):
        h=slack(cloud[i],cloud[k])
        if (i,k) in unit:
            require(h==0,"unit")
        else:
            require(E(0)<h,"diameter")
            margins.append(h)
    require(A[1]<Olo and Olo<Ohi and E(0)<slack(ends[0],A)
            and slack(ends[1],A)<0,"height")
    for O in ends:
        for V in (P,M,Y,S(Y)):
            h=slack(O,V)
            require(E(0)<h,"diameter-O")
            margins.append(h)
    require(len(margins)==20,"pair-count")
    require(dot(v,A)==-f and dot(w,C)==-f and dot(u,P)==f,"center")
    def ratio(n):
        require(E(0)<dot(n,v),"cone")
        return dot(n,j)/dot(n,v)
    low=ratio(diff(Y,A))
    high=min(ratio(diff(O,A)) for O in ends)
    require(low<E("-.50") and E(".157")<high,"arc")
    T=E(".0025")
    require(E(".0035")<2*m*(1-m*m/3) and 2*m<E(".0064"),"beta")
    require(T/(1-T*T/2)<E(".0026") and E(0)<eps and eps<E(".00073"),"pullback")
    require(eps<span and span<E(".157") and
            2*E(".07")/(1-E(".07")*E(".07"))<E(".157"),"range")
    D=2*b-d
    require(E(".199")<D-E(".07")/2 and
            E(".00045")<E(".199")*T*(1-T*T/6) and eps*R+tau<E(".00045"),"germ")
    require(2*R*T+T*T/2<E(".003"),"displacement")
    cuts=(E(".07"),E(".14"),2-2*r)
    require(minus(u,-cuts[-1])==(r,f),"end")
    angular=[]
    for i,U in enumerate((M,A)):
        for z in cuts[i:i+2]:
            vals=[1+f+dot(minus(u,-z),U)-dot(minus(v,-z),O)
                  +dot(minus(w,-z),C) for O in ends]
            require(max(vals)<E("-.007"),"angle")
            angular.append(max(vals).down())
    require(E(".506")<-dot(p,S(Y)) and
            all(E(".56")<dot(step(q),O) for O in ends),"far")
    require(step(A,-1)==(-f,b) and step(C,-1)==lin(-f,v,-b,j) and
            step(P,-1)==lin(-f,w,d,(r,f)),"rotation")
    K=f+(2*d-b)/(2*r)
    N1=f+(b+d)/(2*r)
    Q=b-f/(2*r)
    beta1=b+f/r
    require(E(".434")<K and Q<0 and E(".47")<gamma and E(0)<N1 and
            E(0)<beta1 and E(".42")<K*(1-T*T/2)-2*m/gamma,"face rate")
    require(E(0)<z0 and z0<z1 and 2*z1<T,"witness")
    gaps=[]
    for sign,z in ((-1,z0),(1,z1)):
        ds=D+sign*eps*N1
        dl=-f+sign*eps*beta1
        require(E(0)<ds and dl<0 and E(".23")<ds*(1-T*T/2)+dl*T,"tilt rate")
        s=2*z/(1+z*z)
        gap=s*(ds+dl*z)-eps*(r/3+sign*b)-tau
        require(E(0)<gap,"negative root" if sign<0 else "positive root")
        gaps.append(gap.down())
    s0=2*z0/(1+z0*z0)
    loss=2*(m-z0)*(m-z0)/((1+m*m)*(1+z0*z0)*gamma)
    reject=B-s0*(K-Q*z0)-loss-tau/gamma
    require(E(".00000000015")<reject,"exclude")
    s1=2*z1/(1+z1*z1)
    price=(B+s1*(N1+beta1*z1))/e
    require(price<cap,"price")
    point=E(".15")
    upper=e*(1+cap*(point-eps))+3*tau
    gap=e*(E(old)+E("3.25")*point)-upper
    require((n==150 and gap<0) or (n>=165 and E("1.50e-8")<gap),"price gap")
    return dict(n=n,old_excess_at_15=gap.down(),points=7,pairs=21,diameters=5,other_pair_squared_slack=min(margins).down(),
                angular_endpoint_maxima=angular,tilt_gaps=gaps,negative_contradiction=reject.down(),
                positive_slope_bound=price.down(),forced_intercept=(1-cap*eps).down())


K0=10**26
TABLES={150:172,165:173,180:175,195:176,210:178,225:180,240:181,255:183}

def filecheck(n,m,B,d,z0,z1,cap,Olo,Ohi,old):
    from hashlib import sha256
    if n not in TABLES:
        return None
    fn=HERE/'poly58'/('compact%d.json'%TABLES[n])
    data=fn.read_bytes()
    doc=json.loads(data)
    require(len(doc['lines'])==499,"count")
    e=E(n)/10**6
    eps=e/(a+r/3)
    eta=E("1e-18")
    rows={label:(lin(E(1)/K0,(x,y),0,u),E(t)/K0)
          for ((x,y,t),label,_,_) in doc['lines']}
    for name,source in (("+u",u),("-u",(-u[0],-u[1])),("+w",w),("-w",(-w[0],-w[1])),
                        ("+v",v),("C",p),("E",(-q[0],-q[1])),("tilt",lin(-1,v,-eps,j))):
        x,target=rows[name]
        dx=lin(1,x,-1,source)
        require(dot(dx,dx)<eta*eta and target<f+eta+(eps*r/3 if name=='tilt' else E(0)),"row")
    idx=next(i for i,(_,name,s,t) in enumerate(doc['lines'])
             if name=='right' and 149*t<1000*s and 1000*s<151*t)
    (x,y,t),_,_,_=doc['lines'][idx]
    m=(E(x)/K0,E(y)/K0)
    c,s=dot(m,v),dot(m,j)
    require(E(".98")<c and c<E(1) and E(".149")<s/c and s/c<E(".156"),"direction")
    U=e*(c+E(cap)*(s-eps*c))
    h=E(t)/K0-dot(m,lin(-f,v,a,j))+U+E("3e-13")
    require(E(0)<h,"positive threshold")
    gap=dot(m,m)-h*h
    require((n==150 and gap<0) or (n>=165 and E("3.8e-8")<gap),"actual cut")
    return dict(name=fn.name,sha256=sha256(data).hexdigest(),row=idx,
                ratio=(s/c).down(),difference=gap.down(),reject=n>=165)

def row_check(row):
    n,_,_,_,_,_,cap,_,_,old=row
    e=E(n)/10**6
    eps=e/(a+r/3)
    require(E(old)<1-eps*E(cap), "new intercept")
    require(E(LAST[n])/1000<E(cap), "new slope")
    x=E(".15")
    upper=e*(1+E(cap)*(x-eps))+E("3e-13")
    new_margin=upper-e*(E(old)+E(LAST[n])*x/1000)
    require(E(0)<new_margin,"new point")
    return new_margin.down()


def controls():
    row=ROWS[7]
    refuse=[]
    for tag,axis,change in [
        ("diameter",3,".0079609"),("height",7,".56312875"),("range",10,".158"),
        ("beta",1,".004"),("witness",5,".003"),("negative root",4,".000208"),
        ("positive root",5,".000525"),("exclude",2,".0002101310"),
        ("price",6,"3.20465"),("price gap",9,".99")
    ]:
        t=list(row)+[".156"]
        t[axis]=change
        try:
            certify(*t)
        except ValueError as err:
            require(str(err)==tag,(tag,str(err)))
            refuse.append(tag)
        else:
            raise ValueError(("accepted",tag))
    return refuse


def run(tables):
    cases=[]
    for row in ROWS:
        c=certify(*row)
        c["new_margin_at_15"]=row_check(row)
        if tables and row[0] in TABLES:
            c["file"]=filecheck(*row)
        cases.append(c)
    return dict(arithmetic="Q(sqrt(3)); printed bounds floored at 10^-18",
                fixed=cases,controls=controls(),tables=tables)


if __name__=="__main__":
    require(sys.argv[1:] in ([],["--tables"]),"arguments")
    print(json.dumps(run(bool(sys.argv[1:])),indent=2))
