"""Shared third posture for e=.000270 and the two auxiliary lines, fixed arithmetic."""
from pathlib import Path
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parent))
from entry219b import (Tests,iv,r,k,w,j,v,dot,D,Dprime,sq,sub,half,roots,rot,
                      mul,add,require,zero,N,L,model,E)

W=iv('.000376')
RHO=iv('.99704')
ALPHA=iv('3.25')
FIRST=iv('.01410')
THIRD=iv('.01960')
BMIN=iv('.0299')
BMAX=iv('.11101')
ZMAX=iv('.00635')
DLO=iv('.0134')
DHI=iv('.1070')
RAY=iv('.0000332')
COST=iv('.00079')
# z endpoint, rho lower, support slope, interpolation pair
TAIL=[
    ('.00067','.2241','27.64',0),
    ('.00270','.3301','19.90',2),
    ('.00270','.2207','28.01',0),
    ('.00635','.4661','14.38',4),
    ('.00460','.2928','21.91',2),
    ('.00530','.3405','19.33',2),
    ('.00530','.2973','21.67',2),
    ('.00635','.3736','17.81',3)]


def check(M,high=THIRD,credit=RAY,tilt=COST,w=W,alpha=ALPHA,rho=RHO,
          stop=ZMAX,wmin=DLO,wmax=DHI,beta=iv('.005746')):
    C=Tests()
    a,Da=M.a,M.Da
    p,q=M.S['p'],M.S['q']
    T=a+r/3
    eps=E/T
    H=sub(N(a),(half,Da))
    hv=dot(H,v)
    hj=dot(H,j)
    y=-H[1]
    mu=-dot(q,j)/hj
    nu=dot(q,v)+mu*hv
    cmin=Da-stop
    dmax=D(cmin)
    t=high
    R=1/(1-sq(t)).root()
    C('height',cmin-iv('.13605'))
    C('upper',wmax-BMAX-dmax+cmin)
    C('lower strip',Da-D(M.eta)-iv('.00067'))
    C('lower pair',BMIN+M.eta-Da-wmin)
    C('cosine',iv('.5001')-R/(R+1))
    C('H v',-hv)
    C('H j',hj)
    C('H first',-H[0])
    C('H second',y)
    C('mu',mu)
    C('nu',nu)
    C('q price',mu*y*w-nu*E-credit)
    C('q cost',credit*(eps*p[0]-p[1]-beta*(p[0]+eps*p[1]))-
       beta*(iv('.0051057893911894487378681868')*(eps*p[0]-p[1])+E))
    C('q direction',eps*p[0]-p[1]-beta*(p[0]+eps*p[1]))
    C('q reserve',iv('.00235')-credit)
    C('retained beta',iv('.009')-beta)
    C('contact slope',half+(cmin-2*BMAX)/(2*r)-iv('.45'))
    C('large first',Da-stop-iv('.55')*iv('.012')-iv('1.347')*sq(iv('.012'))-a)
    C('small K',half+(cmin-2*iv('.051'))/(2*r)-iv('.519'))
    C('first',Da-stop-iv('.481')*high-iv('1.347')*sq(high)-a)
    C('directional limit',(iv('.051')+a-Da)*iv('.012')-iv('.75015')*sq(iv('.012'))-E)
    C('limit order',FIRST-iv('.012'))
    C('large root floor',(iv('.032')-tilt)*T-(half+(Da+BMAX)/(2*r))*iv('.012')
       -(dmax+half/r)*iv('.5001')*sq(iv('.012')))
    C('tilt',tilt-E/(2*T*T))
    C('root reserve',w-E*(alpha*hj+rho*hv)/y)
    C('root tilt',T*(1-tilt-rho)-E*alpha)
    C('root small x',iv('.968')-53*E/T)
    C('W sign',H[0]/H[1]+half/r)
    C('W cap',iv('2.26')-H[0]/H[1]-half/r)
    C('W cost',iv('1.347')-(Da+half*half/r+iv('2.26'))*iv('.5001'))
    C('W ratio',iv('1.06')*hj-y)
    C('root floor',(iv('.032')-tilt)*T-(half+(Da+iv('.051'))/(2*r))*t
       -(dmax+half/r)*iv('.5001')*sq(t))
    C('first root',iv('.968')*E-iv('.00067')*(wmax+iv('.75015')*iv('.00067')))
    C('large threshold',(iv('.051')+a-Da)*t-iv('.75015')*sq(t)-E)
    C('large window',(iv('.07')+a-Da)*iv('.0056')-iv('.75015')*sq(iv('.0056'))-E)
    C('large derivative',iv('.07')+a-Da-iv('1.50030')*t)
    def cmax(b,s):
        return b+(iv('1.5')+(2*Da-BMIN)/(2*r))*s+iv('.75')/r*iv('.5001')*sq(s)
    C('large c',iv('.123')-cmax(BMAX,iv('.0056')))
    C('small c',iv('.123')-cmax(iv('.07'),t))
    C('radius',iv('.58')-(half+E)/r)
    C('first threshold',(iv('.051')+a-Da)*FIRST-iv('.75015')*sq(FIRST)-E)
    C('endpoint order',high-FIRST)
    C('endpoint minimum',FIRST-iv('.0056'))
    lines=[tuple(map(iv,row))for row in (
             ('.194','30.90'),('.236','26.35'),('.292','21.95'),
             ('.356','18.49'),('.455','14.62'),('.785','7.42'))]
    C('joint offset',-hv-y/r)
    C('joint drop',hj-iv('.16')*y*iv('2.26'))
    C('joint quadratic',half*(1/r-Da-iv('.25')/r)-iv('.36'))
    C('joint speed',iv('2.26')-1/r)
    for i,row in enumerate(TAIL):
        zz,rr,arg=map(iv,row[:3])
        C.equal('corner '+str(i),zz,
            (iv('.00067'),iv('.0027'),iv('.0027'),stop,
             iv('.0046'),iv('.0053'),iv('.0053'),stop)[i])
        t=(FIRST,iv('.01815'),iv('.0184'),high)[i//2]
        C('time '+str(i),iv('.01961')-t)
        b=iv('.03060') if i<4 else BMIN
        gap=b+M.eta-Da+zz
        C('V '+str(i),gap*t-iv('.75015')*sq(t)-rr*E)
        index=row[3]
        (rl,al),(rh,ah)=lines[index:index+2]
        C('rho lower '+str(i),rr-rl)
        C('rho upper '+str(i),rh-rr)
        C('blend '+str(i),arg-al+(al-ah)*(rr-rl)/(rh-rl))
        h0=Da-zz
        U=(half+(h0-2*b)/(2*r))*t-zz+iv('.36')*sq(t)
        C('reserve '+str(i),U-E*(arg*hj+rr*hv)/y)
        C('direct '+str(i),(half+(h0-2*BMAX)/(2*r))*t-zz-iv('1.347')*sq(t)-w)
    C('initial width',iv('.0027')-iv('.00067'))
    C('final width',stop-iv('.0027'))
    C('high order',high-iv('.0184'))
    C('branch width',stop-iv('.0053'))
    C('common B',iv('.0306')-BMIN)
    return C.stats


def run():
    M=model()
    tests=check(M)
    errors=[]
    def reject(tag,**kw):
        try:check(M,**{k:iv(y)for k,y in kw.items()})
        except ValueError as exc:
            require(tag in str(exc),('wrong refusal',tag,str(exc)))
            errors.append(tag)
        else:raise ValueError(('accepted',tag))
    reject('height',stop='.0064')
    reject('upper',wmax='.104')
    reject('lower pair',wmin='.0157')
    reject('q cost',credit='.00003114')
    reject('q cost',beta='.0058')
    reject('tilt',tilt='.00043')
    reject('root reserve',w='.0002288')
    reject('root tilt',rho='.9983')
    reject('large threshold',high='.006')
    return dict(status='PASS',step=E.rep(),count=len(tests),checks=tests,
                tail=TAIL,reject=errors)


if __name__=='__main__':
    print(json.dumps(run(),sort_keys=True))
