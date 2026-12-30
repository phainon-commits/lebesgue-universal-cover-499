"""Independent support enclosures for the interpolated contacts, FE95 and the twelve circles."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from proof89 import geo as oldgeo,need,stop,readpath,row_check,polygon_check,report_str,S,F,iv,sq,turn,N,dot,FIX,Counter,det,norm,L,D,k,r,half,sub,add,mul,w,eq0
SCHEDULE=[[67374,68054],[68069,68760],[68774,69475],[69490,70057],[70186,70913],[70927,71660],[71674,72418],[72431,73187],[73200,73968],[73981,74641],[74682,75539],[75552,76356],[76368,77185],[77197,78028],[78039,78754],[78797,79725],[79736,80607],[80619,81505],[81516,82416],[82427,83180],[83312,84254],[84265,85211],[85222,86184],[86195,87174],[87185,88045],[88191,89134],[89180,90211],[90221,91270],[91280,92347],[92357,93374],[93453,94449],[94498,95656],[95666,96811],[96821,97987],[97997,99184],[99194,100290],[100343,101603],[101613,102866],[102877,104154],[104164,105465],[105475,106708],[106764,108114],[108125,109501],[109511,110914],[110924,112353],[112364,113773],[113785,115260],[115275,116790],[116800,118345],[118355,119930],[119940,121546],[121556,123089],[123146,124817],[124827,126531],[126542,128280],[128291,130065],[130075,131766],[131829,133676],[133686,135571],[135581,137504],[137515,139478],[139488,141407],[141425,143470],[143481,145568],[145578,147709],[147720,149895],[149905,152126],[152136,154267],[154324,156638],[156648,159011],[159022,161434],[161444,163908],[163917,166248],[166265,168798],[168824,171446],[171455,174132],[174141,176730],[176752,179542],[179550,182398],[182406,185314],[185322,188289],[188297,191326],[191334,194259],[194281,197436],[197442,200662],[200668,203953],[203958,207311],[207316,210735],[210740,214069],[214091,217571],[217606,221235],[221236,224937],[224938,228711],[228710,232557],[232555,236429],[236455,240214],[240240,244288],[244296,248444],[248437,252663],[252654,256958],[256949,261331],[261320,265703],[265732,269999],[270028,274561],[274588,279291],[279271,284056],[284033,288900],[288874,293824],[293797,298826],[298798,300000],[300000,300000],[300000,300000],[300000,300000],[300000,300000],[300000,300000],[300000,300000],[300000,300000],[300000,300000]]
PIECES=[["0","156"],[".19556","85.036"],[".23674","72.722"],[".29347","60.476"],[".35625","50.676"],[".41551","44.042"],[".45453","40.546"],[".850","9.0579214"],[".8754","7.483"],[".900","6.4971128"],[".99613","3.361"],[".99892","3.2722"]]
def geo(P):
    need(type(P['pieces'])is list and P['pieces']==PIECES,'right supports')
    core=oldgeo(P)
    need(P['spin']==SCHEDULE and type(P['spin'])is list and all(type(t)is list and all(type(c)is int for c in t)for t in P['spin']),'spin price table')
    need(P['face']==[".008",".00338"],'E face')
    def support(tag,i,n):
        if tag=='FE95':
            need(type(i)is type(n)is int and i==n==0,'face label')
            (x,y),h=core('E',0,0)
            b=iv(F(1,125))
            m=x-b*y,y+b*x
            eq0(h-half,'old E')
            eq0(norm(m)-1-sq(b),'unnormalized face')
            return m,half+b*(iv(FIX)-iv(F(169,50000)))
        if tag!='Spin':return core(tag,i,n)
        need(type(i)is type(n)is int and n>0 and 42*n<=2000*i<=160*n,'spin label')
        sin=F(i,n)
        index=min(159,int(sin*2000))
        t=iv(sin)
        c=(1-sq(t)).root()
        m=add(mul(t,k),mul(c,w))
        eq0(norm(m)-1,'spin normal')
        eq0(dot(m,k)-t,'spin sine')
        options=[]
        for section in (index-1,index):
            if section<42 or not (section<=2000*sin<=section+1):continue
            lo,hi=SCHEDULE[section-42]
            options.append(F(lo,10**8)+(F(hi-lo,10**8)*(2000*sin-section)))
        rho=max(options)
        C=L(D(iv(FIX))-iv(rho))
        return m,1+dot(m,C)
    return support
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
