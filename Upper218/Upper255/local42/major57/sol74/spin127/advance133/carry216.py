"""Shared third posture for e=.000255 and the two auxiliary lines, fixed arithmetic."""
from pathlib import Path
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parent))
from entry215 import (Tests,iv,r,k,w,j,v,dot,D,Dprime,sq,sub,half,roots,rot,
                      mul,add,require,zero,N,L,model,E)

W=iv('.000355')
RHO=iv('.99720')
ALPHA=iv('3.25')
FIRST=iv('.01395')
THIRD=iv('.01780')
BMIN=iv('.0304')
BMAX=iv('.11078')
ZMAX=iv('.0061')
DLO=iv('.01390')
DHI=iv('.107')
RAY=iv('.0000330')
COST=iv('.00075')
# z endpoint, rho lower, support slope, interpolation pair
TAIL=[
    ('.00063','.225','29.24',0),
    ('.00265','.336','20.80',2),
    ('.00265','.227','29.05',0),
    ('.0061','.468','15.24',4)]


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
    C('height',cmin-iv('.1363'))
    C('upper',wmax-BMAX-dmax+cmin)
    C('lower strip',Da-D(M.eta)-iv('.00063'))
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
    C('first',Da-stop-iv('.55')*high-iv('1.347')*sq(high)-a)
    C('tilt',tilt-E/(2*T*T))
    C('root reserve',w-E*(alpha*hj+rho*hv)/y)
    C('root tilt',T*(1-tilt-rho)-E*alpha)
    C('root small x',iv('.970')-57*E/T)
    C('W sign',H[0]/H[1]+half/r)
    C('W cap',iv('2.26')-H[0]/H[1]-half/r)
    C('W cost',iv('1.347')-(Da+half*half/r+iv('2.26'))*iv('.5001'))
    C('W ratio',iv('1.06')*hj-y)
    C('root floor',(iv('.030')-tilt)*T-(half+(Da+BMAX)/(2*r))*t
       -(dmax+half/r)*iv('.5001')*sq(t))
    C('first root',iv('.970')*E-iv('.00063')*(wmax+iv('.75015')*iv('.00063')))
    C('large threshold',(iv('.0465')+a-Da)*t-iv('.75015')*sq(t)-E)
    C('large window',(iv('.07')+a-Da)*iv('.0054')-iv('.75015')*sq(iv('.0054'))-E)
    C('large derivative',iv('.07')+a-Da-iv('1.50030')*t)
    def cmax(b,s):
        return b+(iv('1.5')+(2*Da-BMIN)/(2*r))*s+iv('.75')/r*iv('.5001')*sq(s)
    C('large c',iv('.123')-cmax(BMAX,iv('.0054')))
    C('small c',iv('.123')-cmax(iv('.07'),t))
    C('radius',iv('.58')-(half+E)/r)
    C('first threshold',(iv('.0465')+a-Da)*FIRST-iv('.75015')*sq(FIRST)-E)
    C('endpoint order',high-FIRST)
    C('endpoint minimum',FIRST-iv('.0054'))
    lines=[tuple(map(iv,row))for row in (
             ('.194','32.76'),('.236','27.94'),('.292','23.28'),
             ('.356','19.61'),('.455','15.50'),('.800','7.42'))]
    C('joint offset',-hv-y/r)
    C('joint drop',hj-iv('.16')*y*iv('2.26'))
    C('joint quadratic',half*(1/r-Da-iv('.25')/r)-iv('.36'))
    C('joint speed',iv('2.26')-1/r)
    for i,row in enumerate(TAIL):
        zz,rr,arg=map(iv,row[:3])
        C.equal('corner '+str(i),zz,(iv('.00063'),iv('.00265'),iv('.00265'),stop)[i])
        t=FIRST if i<2 else high
        gap=BMIN+M.eta-Da+zz
        C('V '+str(i),gap*t-iv('.75015')*sq(t)-rr*E)
        index=row[3]
        (rl,al),(rh,ah)=lines[index:index+2]
        C('rho lower '+str(i),rr-rl)
        C('rho upper '+str(i),rh-rr)
        C('blend '+str(i),arg-al+(al-ah)*(rr-rl)/(rh-rl))
        h0=Da-zz
        U=(half+(h0-2*BMIN)/(2*r))*t-zz+iv('.36')*sq(t)
        C('reserve '+str(i),U-E*(arg*hj+rr*hv)/y)
        C('direct '+str(i),(half+(h0-2*BMAX)/(2*r))*t-zz-iv('1.347')*sq(t)-w)
    C('initial width',iv('.00265')-iv('.00063'))
    C('final width',stop-iv('.00265'))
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
    reject('height',stop='.0062')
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
