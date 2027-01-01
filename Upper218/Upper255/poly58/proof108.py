"""Reconstruct the top line and the contact fan from old real bounds before rounding."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from proof95 import (geo as oldgeo,need,stop,readpath,row_check,polygon_check,report_str,
                     S,F,iv,sq,dot,FIX,Counter,det,norm,r,half,sub,add,mul,eq0,SCHEDULE,PIECES)
from check60 import top,h_of,region,rot

def constants108():
    a=iv(F(FIX))
    b,c,_=region(a,radii=[iv('1e-29')]*3,steps=6)['x']
    _,_,_,R,U,Q,T,_=top(h_of(a,b,c),b,c)
    n=sub(T,Q)
    eq0(norm(n)-1,'unperturbed normal')
    eq0(dot(n,sub(U,T)),'unperturbed chord')
    need(det(n,sub(U,T)).l>0,'upper chord direction')
    return n,U

def geo(P):
    core=oldgeo(P)
    need(P.get('upper108')==['5.50','.045'] and P.get('contact108')=='PrI/-v/250','new constants')
    need(P.get('side108')==['.00561','.00497'],'new side constants')
    need(P['slant']==0 and P['kappa']=='0' and not any(P['pads'].values()),'extra pads')
    n,U=constants108()
    normal,H=core('TU',0,0)
    eq0(dot(n,normal)-1,'original tilt')
    m,B=core('PrI',1,1)
    s,C=core('-v',0,0)
    eq0(norm(m)-1,'endpoint unit length')
    need(det(m,s).l>0 and dot(m,s).h<0,'right endpoint ordering')
    def support(tag,i,d):
        if tag=='Cut108':
            need(type(i)is type(d)is int and i==d==0,'cut label')
            t=rot(n)
            delta=iv(F(11,20000))
            return add(normal,mul(delta,t)),H+delta*(dot(t,U)-iv(F(9,200)))
        if tag=='Balance108':
            need(type(i)is type(d)is int and i==d==0,'side label')
            (x,y),h=core('E',0,0)
            b=iv(F(561,10**5))
            eq0(h-half,'tangent')
            return (x-b*y,y+b*x),h+b*(iv(FIX)-iv(F(497,10**5)))
        if tag=='Rv108':
            need(type(i)is type(d)is int and 0<250*i<=d,'contact label')
            l=iv(F(i,d))
            a=add(m,mul(l,s))
            length=(1+2*l*dot(m,s)+sq(l)*norm(s)).root()
            eq0(norm(a)-sq(length),'right fan')
            return a,B-1+l*C+length
        return core(tag,i,d)
    return support
def verify(doc,plan,limit,expected=None):
    rows=doc['lines']
    need(type(doc['mesh'])is int and doc['mesh']in (1,96),'mesh')
    need(doc['version']==1 and doc['grid']==10**26 and doc['area_unit']==2*10**48,'scales')
    need(doc['parameters']==plan and doc['count']==len(rows)>=3 and
         (expected is None or len(rows)==expected),'parameter declaration')
    need(doc['parts']==dict(Counter(x[1]for x in rows)),'part counts')
    need(all(type(row)is list and len(row)==4 and type(row[1])is str and
             type(row[2])is type(row[3])is int for row in rows),'strict labels')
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
