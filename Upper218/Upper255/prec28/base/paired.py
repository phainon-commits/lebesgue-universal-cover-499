"""Necessary area inside the fixed two-cut hexagon. See FRAME.md.
Use with force_tail.py and force_abz.py. No optimisation oracle.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from local import *

a,_,c0,E=map(iv,original)
a1=D(a)
WNEG=(half,-r)
_,Ue,Te,Z,Zb,p,q=lower(a,E)
Ie=sub(Zb,q)
Ic=add((-half,a),p)
Pr=add(N(a),v)
G=L(a1)
Pl=add(G,w)
Dpt=(O,-2*r/3)
Bpt,Fpt,Hpt=(half,r/3),(-half,r/3),(-half,-a)
def X(b,c):return meet(N(b),L(c))
Ipt=X(a,a)
Apr=(-Pr[0],Pr[1])
def DD(s,t):return det(sub(s,Bpt),sub(t,Bpt))
def hull2(points):
    return tuple(hull([p0[i] for p0 in points]) for i in range(2))
def ranges(st,nd,n):
    for i in range(n):
        yield st+(nd-st)*span(F(i,n),F(i+1,n))
class Checks:
    def __init__(self):self.stats={}
    def pos(self,key,x):
        if x.l<=0:raise ValueError(key+' '+str(x.rep()))
        old,count=self.stats.get(key,(x.l,0))
        self.stats[key]=min(old,x.l),count+1
    def report(self):
        return {k:[I(a0,a0).rep()[0],n] for k,(a0,n) in self.stats.items()}

def core(b,c):
    d=D(c)
    M,R,Lc=(-half,d),N(b),L(c)
    x=X(b,c)
    z=mirror(X(-b,d))
    return M,R,Lc,x,z

def envelopes(b,c,checkp):
    M,R,Lc,x,z=core(b,c)
    d=M[1]
    for left,right in [(M,x),(M,R),(R,Lc),(Lc,z),(x,z)]:
        checkp('five remaining distances',1-norm(sub(left,right)))
    A1=sub(z,M)
    A2=turn(WNEG,sub(x,R))
    A3=turn(v,sub(Lc,M))
    A4=sub(z,R)
    A5=turn(WNEG,sub(x,Lc))
    prev=u
    for curr in [A1,A2,A3,A4,A5,v]:
        checkp('positive cosine',curr[0])
        checkp('ordered phases',det(prev,curr))
        prev=curr
    na=turn(v,q)
    for point in (x,mirror(z)):checkp('A+ blocker',dot(na,point)-half)
    for point in (z,mirror(x)):checkp('B+ blocker',dot(q,point)-half)
    checkp('first and last sections',b+c-d-half*A1[1]/(1+A1[0]))
    def coeff(g,h):return dot(turn(g,u),z)-dot(turn(g,v),h[0])+dot(turn(g,w),h[1])
    sm=coeff((O,ONE),(R,Lc))
    if sm.h>=0:
        cm=coeff(u,(R,Lc))
        checkp('second section',half*half-cm*cm-sm*sm)
    else:
        checkp('second section sine alternative',-sm)
    cm=coeff(u,(x,M));sm=coeff((O,ONE),(x,M))
    checkp('fourth section',half*half-cm*cm-sm*sm)

def cover_range(b,cL,cH,checks,depth=0):
    # Adaptive bisection, no cells discarded.
    temp=Checks()
    try:envelopes(b,hull([cL,cH]),temp.pos)
    except ValueError as exc:
        if depth>=24:raise ValueError((b,cL,cH,exc))
        mid=(cL+cH)/2
        return cover_range(b,cL,mid,checks,depth+1)+cover_range(b,mid,cH,checks,depth+1)
    for key,(low,count) in temp.stats.items():
        prev,n=checks.stats.get(key,(low,0))
        checks.stats[key]=min(low,prev),n+count
    return 1

BVALUES=[F('.036838')]+[F(i,1000) for i in range(40,125,4)]
BVALUES[6]=F('.0612027335')
def first_c(i):return c0 if i==0 else a
def pair(i,c):
    b=iv(BVALUES[i])
    return X(b,c),X(-b,D(c))
def stations():
    checks=Checks()
    checks.pos('M F+ factor',-p[1])
    checks.pos('D decreasing',r*(3*half/2+r*a)-half)
    checks.pos('a < c0',c0-a)
    checks.pos('c0 < D(a)',a1-c0)
    nums=[]
    start,end=sub(Ipt,L(a)),sub(Apr,L(a))
    checks.pos('mirror arc acute',dot(start,end))
    checks.pos('mirror arc direction',det(start,end))
    for i,bval in enumerate(BVALUES):
        b=iv(bval)
        for b0 in (b,-b):
            pt=sub(X(b0,a),L(a))
            checks.pos('fixed mirror arc, start',det(start,pt))
            checks.pos('fixed mirror arc, end',det(pt,end))
        nums.append(cover_range(b,first_c(i),a1,checks))
    return nums,checks.report()


def unpack(vec):
    return tuple(s.v for s in vec),tuple(s.d[0] for s in vec),tuple(s.h[0] for s in vec)

def traces(i,n):
    # Enclosures of values, derivatives and second derivatives over all c.
    # Centre the values by Taylor's theorem to avoid dependency blowup.
    low=first_c(i)
    boxes=[]
    for cc in ranges(low,a1,n):
        cc0=I((cc.l+cc.h)//2,(cc.l+cc.h)//2)
        ps=pair(i,cc0)
        data=[]
        for raw,z in zip(pair(i,var(cc,0)),ps):
            _,d,h=unpack(raw)
            val=add(z,mul(cc-cc0,d))
            data.append((val,d,h))
        boxes.append(tuple(data))
    full=tuple(hull2([row[t][0] for row in boxes]) for t in range(2))
    return boxes,full

def direction(t):
    sx,sy=sub(t,Bpt)
    require(sx.h<0,'ray is not left of B')
    return sy/sx

def polar(data,checks):
    # Use separate cells for directions instead of slopes of a large XY box.
    slopes=[tuple(hull([direction(cell[k][0]) for cell in cells]) for k in range(2))
            for cells,_ in data]
    chain=[direction(Ipt)]+[s[0] for s in reversed(slopes)]+[s[1] for s in slopes]+[direction(Pl)]
    for l0,h0 in zip(chain,chain[1:]):checks.pos('fan order',h0-l0)

def check_curves(data,weights,checks,first_fixed):
    # The weighted signed area is separately concave.
    allpos=[row[1] for row in data]+[(Ipt,Pl)]
    y00=allpos[0][1]
    if first_fixed:
        y00=pair(0,c0)[1]
        allpos[0]=(allpos[0][0],y00)
    for i,(cells,_) in enumerate(data):
        if first_fixed and i==0:continue
        xn,yn=allpos[i+1]
        if i>0:xp,yp=allpos[i-1]
        for (x,dx,ddx),(y,dy,ddy) in cells:
            if i==0:
                curv=det(ddx,sub(y,xn))+det(ddy,sub(yn,x))+2*det(dx,dy)
            else:
                W=sum(weights[:i])
                # The x side can skip some initial stations. The y side never does.
                curv=W*det(ddx,sub(xp,xn))+weights[i]*det(ddx,sub(y00,xn))+det(ddy,sub(yn,yp))
            checks.pos('minus twice second derivative',-curv)
def area_weights(fixed):
    if not fixed:return [F(1)]+[F(0)]*len(BVALUES)
    return [F(0)]+[F(2,25)]*5+[F(3,5)]+[F(0)]*(len(BVALUES)-6)


def rest(checks):
    # Only three independent circular sectors are used here.
    chain=[Pr,Ipt,Pl,Fpt,Hpt,Te,Ie,N(a),Dpt,G,Ic,Z]
    for t in chain[:-1]:checks.pos('left of B',half-t[0])
    for s,t in zip(chain,chain[1:]):checks.pos('outside order',DD(s,t))
    checks.pos('final ray down',Bpt[1]-Z[1])
    total=sum(DD(s,t) for i,(s,t) in enumerate(zip(chain,chain[1:])) if i!=1)/2
    for idx,o in [(0,N(a)),(5,Zb),(9,(-half,a))]:
        p0,p1=chain[idx:idx+2]
        x,y=sub(p0,o),sub(p1,o)
        checks.pos('acute sectors',dot(x,y))
        h=det(x,y)
        checks.pos('positive sectors',h)
        m=span(0,F((h/(1+dot(x,y))).h,S))
        t=turn(circle(m),x)
        checks.pos('arc left of B',half-o[0]-t[0])
        if idx==0:
            checks.pos('Pr angle derivative increasing',dot(sub(o,Bpt),rot(t)))
        else:checks.pos('arc positive angular derivative',1+dot(sub(o,Bpt),t))
        total+=circle_area(J(h)).v
    return total

def transitions(weights,fixed):
    n=len(BVALUES)
    require(sum(weights)==1 and len(weights)==n+1 and min(weights)>=0,'weights')
    require((weights[0]==0 if fixed else weights[0]==1) and weights[-1]==0,'first and last weights')
    options=[[pair(i,first_c(i)),pair(i,a1)] for i in range(n)]
    options.append([(Ipt,Pl)])
    answers=[]
    for index in ([0] if fixed else [0,1]):
        x0,y0=options[0][index]
        states=[(weights[0]*DD(x0,y0),[index],x0,y0)]
        for i in range(1,n+1):
            new=[]
            for j,(x,y) in enumerate(options[i]):
                prices=[(v0+sum(weights[:i])*DD(x,xp)+DD(yp,y)+weights[i]*DD(x,y0),path+[j])
                        for v0,path,xp,yp in states]
                # A min of lower endpoints is a lower bound on the min.
                v0,path=min(prices,key=lambda z:z[0].l)
                new.append((v0,path,x,y))
            states=new
        answers.append((states[0][0]/2,states[0][1][:-1]))
    return answers

def prove(n=32):
    nums,angle=stations()
    ck=Checks()
    data=[traces(i,n) for i in range(len(BVALUES))]
    polar(data,ck)
    base=rest(ck)
    paths=[]
    for fixed in [False,True]:
        weights=area_weights(fixed)
        check_curves(data,weights,ck,fixed)
        for value,options in transitions(weights,fixed):
            bound=base+value
            require(F(bound.l,S)>F('.84407871'),'target not verified')
            paths.append({'fixed_y0':fixed,'weights':[str(s) for s in weights],
                          'minimizer_of_lower_bounds':options,'area_lower':bound.rep()[0]})
    return {'status':'PASS','scope':'convex universal covers within the fixed two-cut hexagon',
            'prerequisites':['force_abz.py','force_tail.py','FRAME.md'],
            'a':str(original[0]),'c0':str(original[2]),'b_values':[str(f) for f in BVALUES],
            'angular_subdivision':nums,'angular_cells':sum(nums),'angular_margins_and_counts':angle,
            'exterior_area':base.rep(),'subintervals_per_station':n,'area_margins_and_counts':ck.report(),
            'cases':paths,'lower_bound':min(x['area_lower'] for x in paths)}
if __name__=='__main__':print(json.dumps(prove(),indent=2))
