"""Optional local parameter search. This is only a discovery calculation.
Run: python -I -S -B explore.py 0.000278 1e-15
The output rounds the four geometric/angle parameters to 16 decimal places.
The inset choice and proof of universality are separate. See check.py.
"""
from argparse import ArgumentParser
from decimal import Decimal as D, getcontext
from math import comb

getcontext().prec=62
one=D(1)
half=one/2
r=D(3).sqrt()/2
u=(one,D(0))
v=(half,r)
w=(-half,r)
j=(-r,half)
k=(r,half)

def plus(x,y): return (x[0]+y[0],x[1]+y[1])
def scale(c,x): return (c*x[0],c*x[1])
def diff(x,y): return plus(x,scale(-1,y))
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def turn(x): return (-x[1],x[0])
def cross(x,y): return dot(turn(x),y)
def rotate(c,x): return plus(scale(c[0],x),scale(c[1],turn(x)))
def reflect(x): return diff(scale(2*dot(v,x),v),x)
def circle(q): return ((1-q*q)/(1+q*q),2*q/(1+q*q))
def m(d): return (-half,d)
def n(b): return plus(scale(-half,v),scale(b,j))
def ell(c): return plus(scale(-half,w),scale(c,k))
def d_map(c): return (c-r)/2+(1-(D('0.75')+r*c)**2).sqrt()
def near(a,b):
    offset=diff(b,a)
    return plus(scale(half,plus(a,b)), scale((1/dot(offset,offset)-half**2).sqrt(),turn(offset)))
def top(b,c): return near(n(b),ell(c))
def side(point,normal,tangent):
    return dot(tangent,point)-(1-(dot(normal,point)+half)**2).sqrt()
def arc(start,end,center):
    si=cross(diff(start,center),diff(end,center))
    return sum(si**(2*i+1)*comb(2*i,i)/(4**i*(2*i+1)) for i in range(1,28))/2

def calculate(a,b,c,t=None,levels=0,eps=D(0)):
    d=d_map(c)
    R,U=top(b,c),top(-b,d)
    Q=ell(a)
    gap=diff(R,Q)
    gap2=dot(gap,gap)
    T=plus(Q,scale(1/gap2,diff(gap,scale((gap2-1).sqrt(),turn(gap)))))
    edge=diff(U,R)
    slant=diff(T,Q)
    # dot(slant,edge) = det(slant,-J(edge))
    corner=-dot(slant,edge)
    left,mid,right=reflect(U),n(b),ell(c)
    cos_coefficient=dot(left,u)-dot(mid,v)+dot(right,w)
    sin_coefficient=dot(left,turn(u))-dot(mid,turn(v))+dot(right,turn(w))
    amplitude=(cos_coefficient**2+sin_coefficient**2).sqrt()
    if t is None:
        t=sin_coefficient/(amplitude+cos_coefficient)
    cos,sin=circle(t)
    value_u=cos_coefficient*cos+sin_coefficient*sin-half
    H=diff(ell(c),m(d))
    pb=diff(U,n(-b))
    pc=diff(U,ell(d))
    mu=sin/cross(scale(-1,w),H)
    gy=plus(reflect((cos,sin)),diff(scale(sin/dot(pb,j),pb),scale(mu*H[1]/dot(pc,k),pc)))
    values=(value_u,corner,value_u+dot(gy,diff(R,U)),t)
    if not levels:
        return values

    def curve(s):
        x=plus(R,scale(s,diff(T,R)))
        return top(-side(x,v,j),d_map(side(x,w,k)))

    p=circle(-2*a)
    q=rotate(v,p)
    B,F,D0=(half,r/3),(-half,r/3),(D(0),-2*r/3)
    Z,Zb=(half,-a),plus(n(-a),v)
    Hpt=diff(Z,u)
    f=(-r,half)
    e0=(-r,-half)
    r0=scale(-half/dot(p,f),f)
    s0=(1-(half-r0[0])**2).sqrt()-r0[1]
    proj=half-eps-dot(e0,Z)
    Ue=plus(Z,diff(scale(proj,e0),scale((1-proj*proj).sqrt(),turn(e0))))
    Te=near((half,-s0),Zb)
    Ie,Ic=diff(Zb,q),plus(m(a),p)
    G=ell(d_map(a))
    Pr,Pl=plus(n(a),v),plus(G,w)
    I0,V=top(a,a),curve(one)
    chain=(F,Hpt,Ue,Te,Ie,n(a),D0,G,Ic,Z,B,Pr,I0,T,R,U,V,Pl,F)
    poly=sum(map(cross,chain,chain[1:]))/2
    arcs=sum(arc(*arg) for arg in ((Hpt,Ue,Z),(Te,Ie,Zb),(G,Ic,m(a)),(Pr,I0,n(a)),(I0,T,Q),(V,Pl,G)))
    # Richardson extrapolation of Green's integral on inscribed polygonal chains.
    table=[]
    for power in range(levels):
        steps=2**power
        current=U
        total=D(0)
        for step in range(1,steps+1):
            following=curve(D(step)/steps)
            total+=cross(current,following)
            current=following
        row=[(total-cross(U,V))/2]
        for order in range(1,power+1):
            row.append(row[-1]+(row[-1]-table[-1][order-1])/(4**order-1))
        table.append(row)
    derivative=scale(D('1e16'),diff(curve(D('1e-16')),U))
    corner_next=cross(scale(-1,turn(edge)),scale(-1,turn(derivative)))
    return (*values, poly+arcs+table[-1][-1],corner_next,Ue,half-dot(e0,Ue))

def active(b, margin='1e-13', corner_margin=None):
    a,c=D('.12531426'),D('.12569503')
    h=D('1e-17')
    value_target=D(margin)
    corner_target=D(margin if corner_margin is None else corner_margin)
    for _ in range(7):
        val,shape,*_=calculate(a,b,c)
        a_val,a_shape,*_=calculate(a+h,b,c)
        c_val,c_shape,*_=calculate(a,b,c+h)
        deriv=((a_val-val)/h,(c_val-val)/h,(a_shape-shape)/h,(c_shape-shape)/h)
        va,vc,sa,sc=deriv
        determinant=va*sc-vc*sa
        a-=((val-value_target)*sc-(shape-corner_target)*vc)/determinant
        c-=(va*(shape-corner_target)-sa*(val-value_target))/determinant
    return a,b,c

base=tuple(map(D,('.12531426','.03683328','.12569503','.04944907')))

def local_search(eps, margin):
    def area_at(b, chord, corner=None, levels=7):
        p = active(b, chord, corner)
        return calculate(*p, levels=levels, eps=eps)[4]

    b = base[1]
    for h in map(D, ('1e-6', '1e-7', '1e-8', '1e-9', '1e-10', '1e-11')):
        left, center, right = (area_at(p, margin) for p in (b-h, b, b+h))
        first = (right-left)/(2*h)
        curvature = (right+left-2*center)/(h*h)
        b -= first/curvature

    point = active(b, margin)
    t = calculate(*point)[3]
    rounded = tuple(D(format(x, '.16f')) for x in (*point, t))
    area_reference = area_at(b, margin)
    h = D('1e-9')
    slope_chord = (area_at(b, margin+h, margin)-area_reference)/h
    slope_corner = (area_at(b, margin, margin+h)-area_reference)/h
    return rounded, curvature, slope_chord, slope_corner


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('eps', type=D, help='inward chord shift')
    parser.add_argument('margin', type=D, help='target for each of the two active constraints')
    args = parser.parse_args()
    if not args.eps.is_finite() or not args.margin.is_finite() or args.eps < 0 or args.margin <= 0:
        parser.error('eps must be nonnegative and margin must be positive')
    point, curvature, slope_chord, slope_corner = local_search(args.eps, args.margin)
    chord, corner, val_r, _, area, next_corner, left, actual_eps = calculate(
        *point, levels=8, eps=args.eps
    )
    if min(chord, corner, val_r, next_corner) <= 0:
        parser.error('rounded parameters failed a checked geometric inequality')
    print('EXPLORATORY ONLY. Verify the actual certificate with check.py.')
    print('eps', args.eps, 'margin', args.margin)
    print('a b c tan_half_delta', *point)
    print('area', area)
    print('val_U convexity_R val_R next_corner', chord, corner, val_r, next_corner)
    print('Ue', *left, 'actual_eps', actual_eps)
    print('curvature and slack slopes', curvature, slope_chord, slope_corner)
    print('area level 7 to 8 change', area-calculate(*point, levels=7, eps=args.eps)[4])


if __name__ == '__main__':
    main()
