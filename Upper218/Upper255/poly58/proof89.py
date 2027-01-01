"""Check extra VP supports by their rational sine, independently of chart interpolation."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from proof82 import geo as oldgeo,need,stop,readpath,row_check,polygon_check,report_str,S,F,iv,sq,turn,N,dot,FIX,Counter,det,norm,L,D,k,r,half,sub,add,mul,w
from check60 import eq0
def geo(P):
    core=oldgeo(P)
    expected=[240,275,300,325,345,365,380,395,410,425,440,450]
    need(P['belt']==expected and all(type(p)is int for p in P['belt']) and
         P['step']=='.0001' and P['cutoff']=='.0195' and P['pads']['low']==0,
         'unsupported low VP charges')
    def support(tag,i,n):
        if tag!='Belt':return core(tag,i,n)
        need(type(i)is type(n)is int and n>0 and 6*n<=1000*i and 2000*i<39*n,'belt label')
        sin=F(i,n)
        p=F(expected[min(11,1000*i//n-6)],100)
        t=iv(sin)
        c=(1-sq(t)).root()
        m=add(mul(t,k),mul(c,w))
        eq0(norm(m)-1,'length of the belt normal')
        eq0(dot(m,k)-t,'sine of the belt normal')
        C=L(D(iv(FIX))-iv(p/10000))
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
