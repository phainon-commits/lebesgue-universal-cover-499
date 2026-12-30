"""Dual bound from an opposite contact, including its other supporting strip."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from proof70 import (geo as oldgeo,need,stop,readpath,row_check,polygon_check,report_str,
                     S,F,iv,sq,turn,v,j,N,dot,FIX,Counter,det,norm,L,D,k,r,half,sub,add,mul)
from check60 import w,eq0,unit
def geo(P):
    need(P.get('contact')=='TU-w/6','unknown contact method')
    get=oldgeo(P)
    t,h=get('TU',0,0)
    a,d=get('-w',0,0)
    width=norm(t).root()
    need(dot(t,k).l>0 and width.l>0,'contact orientation')
    eq0(norm(a)-1,'side length')
    eq0(d-half,'uncharged side')
    def support(tag,i,n):
        if tag!='TW':
            need(tag!='IT','replaced arc')
            return get(tag,i,n)
        need(type(i)is int and type(n)is int and 0<=i<n,'contact index')
        ratio=iv(F(n-i,6*n))
        need(ratio.l>0,'nonnegative cone')
        y=add(t,mul(ratio,a))
        den=norm(y).root()
        need(den.l>0,'dual normalization')
        return unit(y),1+(h-width+ratio*d)/den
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
