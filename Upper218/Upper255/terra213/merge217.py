"""Intersection with a certified extra long-side support, lambda=67/5000.
The normal and offset are re-enclosed from the parent two-equation proof.
"""
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import merge216 as m
from merge216 import need,checked,unpack,stop
import endpoint215 as ep

PIN214='3c6d56fd0c5d22ec545e1020c2058c35182b5e1a9104cdb1432b8148f5b53835'
PIN215='24e66750e9d2dee2315bbe94b1ae73711b54b133fe9ba651b1a38ee8bb57ad31'
TAG='top217'
ANGLE=Q(67,5000)
PIVOT=Q('.00659')


def independent(upper,angle,pivot,source):
    """Use the independently enclosed normal, endpoints and signed offset."""
    path=upper/'supports.py'
    checked(path,m.base.SUPPORTS)
    spec=spec_from_file_location('sharp_parent',path)
    z=module_from_spec(spec)
    spec.loader.exec_module(z)
    n,proof=z.solve()
    b,c=(z.I(*box) for box in proof['bounds'])
    U=z.meet(z.N(-b),z.L(z.D(c)))
    W=z.L(z.a+z.iv('.0006681'))
    t=z.J(n)
    lam=z.iv(angle)
    omega=z.iv(pivot)
    l0=z.iv('.008823')
    m0=z.plus(n,z.vec(l0,t))
    normal=z.plus(n,z.vec(lam,t))
    # Cancel n.U in m.U-Y before enclosing the scalar support.
    h=(1+l0*l0).root()+z.dot(m0,W)+(lam-l0)*(z.dot(t,U)-omega)
    Y=z.dot(normal,U)-h
    lo,hi=map(Q,source['Y'])
    need(lo<=Q(Y.l,z.S)<=Q(Y.h,z.S)<=hi,'off-axis enclosure')
    need(z.K==m.K and z.S==10**66 and z.A==m.A,'parent scale')

    def margin(coeff):
        a,b,C=coeff
        need(all(type(k) is int for k in coeff),'endpoint integers')
        loss=sum((z.iv(Q(k,z.K))-v).mag() for k,v in zip((a,b),normal,strict=True))
        return (z.iv(Q(C,z.K))-h).l-loss

    raw=margin(source['line'])
    need(raw>0,'raw endpoint')
    X,Y=(v.l*z.K//z.S for v in normal)
    C=-((-((h.h+normal[0].h+normal[1].h)*z.K))//z.S)-X-Y
    new=[X,Y,C]
    val=margin(new)
    need(val>=0 and margin([X,Y,C-1])<0,'sharp endpoint')
    return new,margin,dict(raw_slack=raw,sharp_slack=val,scale=z.S,normal=[v.pair() for v in normal],
                           offset=h.pair(),parent_line=source['line'],line=new)


class Proof(m.Proof):
    version=217
    goal=Q('.844074228234801')

    def __init__(self,upper,mode):
        super().__init__(upper,mode)
        stop()
        checked(m.base.CONTACT/'endpoint214.py',PIN214)
        checked(m.base.CONTACT/'endpoint215.py',PIN215)
        report=ep.verify(upper)
        expect=dict(tried=1210,split=541,height=32,tilt=26,third=357,paid=254)
        need(report['initial']==128 and report['counts']==expect,'angle tree')
        need(report['checks']==[60,36] and Q(report['worst'][1][0])>Q('.00002122406')
             and Q(report['static_cut'][0])>Q('.000000015229'),'positive margins')
        self.anchor,self.margin,self.sharp=independent(upper,ANGLE,PIVOT,report)
        self.long=report
        stop()

    def more(self):
        return [[self.anchor,TAG,ANGLE.numerator,ANGLE.denominator]]

    def check_row(self,row):
        coeff,tag,i,d=unpack(row)
        if tag==TAG:
            need((i,d)==(ANGLE.numerator,ANGLE.denominator),'long angle')
            need(self.margin(coeff)>=0,'long support')
            need(coeff==self.anchor,'line identity')
        else:
            super().check_row(row)

    def controls(self,doc,examples):
        rejected=super().controls(doc,examples)
        need(TAG in examples,'missing endpoint')
        X,Y,C=self.anchor
        for why,row in (
            ('long support',[[X,Y,C-1],TAG,67,5000]),
            ('line identity',[[X,Y,C+1],TAG,67,5000]),
            ('long angle',[[X,Y,C],TAG,68,5000]),
        ):
            try:
                self.check_row(row)
            except ValueError as ex:
                need(str(ex)==why,('wrong endpoint rejection',why,str(ex)))
                rejected.append(why)
            else:
                raise ValueError(('accepted',why))
        return rejected

    def validate(self,doc):
        result=super().validate(doc)
        need(result['families'][TAG]==1,'single endpoint')
        result.update(endpoint=self.long,sharp=self.sharp)
        return result


if __name__=='__main__':
    m.cli(Proof)
