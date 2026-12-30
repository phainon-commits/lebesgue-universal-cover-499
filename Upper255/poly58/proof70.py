"""Independent multiple-circle comparison and genuine low VP supports. All other rows use the certified base construction."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from check60 import (need,stop,readpath,geo as base_geo,row_check,polygon_check,report_str,
                     S,F,iv,sq,turn,v,j,N,dot,FIX,Counter,det)
from check60 import outside_max,add,mul,norm,L,D,k,r,half,sub
def geo(P):
    get=base_geo(P)
    a=iv(FIX);e=iv(P['step'])
    active=[sub(N(a-e*iv(y)),mul(e*iv(x),v)) for x,y in P['pieces']]
    def support(tag,i,n):
        if tag=='-v':
            m,h=get(tag,i,n)
            z=P['slant']*sq(e)/(a+r/3)
            return sub(m,mul(z,j)),h+z*(r/3+iv(P['offset']))
        if tag=='VP':
            m,h=get(tag,i,n)
            if dot(m,k).h<iv(P['cutoff']).l:
                h=1+dot(m,L(D(a)))+P['pads']['low']*sq(e)
            return m,h
        if tag!='PrI':return get(tag,i,n)
        need(type(i)is type(n)is int,'arc code')
        if i<0:
            need(2<=-i<=len(active) and n==0,'join label')
            separation=sub(active[-i-2],active[-i-1])
            c=dot(v,separation)
            d=dot(j,sub(active[-i-1],active[-i-2]))
            need(c.l>0 and d.l>0,'directed chord')
            q=c/(d+(sq(c)+sq(d)).root())
            m=turn(v,((1-sq(q))/(1+sq(q)),2*q/(1+sq(q))))
            end,_=get('PrI',1,1)
            need(det(v,m).l>0 and det(m,end).l>0,'out of arc')
        else:
            need(i>=0,'invalid contact')
            m,_=get(tag,i,n)
        b=outside_max(*(dot(m,C) for C in active))
        return m,1+b+P['pads']['PrI']*sq(e)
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
