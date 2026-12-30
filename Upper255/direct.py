"""Independent integer intersections and signed trapezoids. Also check inherited rows."""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction
from collections import Counter
import json,sys

H=Path(__file__).resolve().parent/'poly58'
FILES={'compact186.json','compact187.json','compact188.json','dense186.json'}
UNIT=10**72

def need(ok,why):
    if not ok:raise ValueError(why)

def vertex(m,n):
    a,b,c=m
    u,v,w=n
    d=a*v-b*u
    need(d>0,'turn')
    return c*v-b*w,a*w-c*u,d

def integral(lines,full=False):
    n=len(lines)
    need(n>=3 and all(len(z)==3 and all(type(t)is int for t in z)
                      and z[2]>0 for z in lines),'coefficients')
    def later(m):
        a,b,_=m
        return b<0 or (b==0 and a>0)
    turns=sum(not later(lines[i-1]) and later(lines[i]) for i in range(n))
    need(turns==1,'single turn')
    verts=[vertex(lines[i-1],m) for i,m in enumerate(lines)]
    lo=hi=0
    for i,(a,b,c) in enumerate(lines):
        x,y,d=verts[i]
        X,Y,D=verts[(i+1)%n]
        dx,dy=X*d-x*D,Y*d-y*D
        need(a*x+b*y==c*d and a*X+b*Y==c*D,'on line')
        need(a*dy-b*dx>0,'forward edge')
        if full:
            need(all(u*x+v*y<=w*d for u,v,w in lines),'nonlocal support')
        # Enclose 2 int x dy over this edge, including negative summands.
        p=(x*D+X*d)*dy*UNIT
        q=(d*D)**2
        lo+=p//q
        hi-=(-p)//q
    need(0<lo<=hi<=lo+n,'interval')
    return lo,hi

def inherited(kind,rows):
    sys.path.insert(0,str(H))
    from check60 import row_check
    from proof108 import geo
    from patch152 import SOURCES
    from patch159 import table
    raw=(H/(kind+'108.json')).read_bytes()
    need(sha256(raw).hexdigest()==SOURCES[kind][1],'parent digest')
    data=json.loads(raw)
    need(data['count']==len(data['lines'])==SOURCES[kind][0],'parent count')
    conf=data['parameters']
    need(conf['kappa']=='0' and all(v==0 for v in conf['pads'].values()),'parent pads')
    angles=geo(conf)
    replacement=table()
    tags={'+u','-u','+v','+w','-w','C','E','HUe','TeIe','GIc'}
    nums=set()
    parts=Counter()
    for m,tag,i,d in rows:
        if d:
            need(tag in ('right','join','tilt','left','top'),'movable label')
            continue
        need(type(i)is int and 0<=i<len(data['lines']) and i not in nums,'parent index')
        nums.add(i)
        src=data['lines'][i]
        need(src[1]==tag,'parent label')
        if tag in replacement:
            need(m==replacement[tag],'two replacements')
        else:
            need(tag in tags and m==src[0],'unchanged row')
            row_check(angles,src)
        parts[tag]+=1
    need(set(parts)==tags|set(replacement),'inherited directions')
    return dict(parts)

def controls():
    box=[[1,0,1],[0,1,1],[-1,0,1],[0,-1,1]]
    need(integral(box,True)==(8*UNIT,8*UNIT),'square')
    bad=[]
    for tag,lines in [('turn',box[::-1]),('single turn',box+box),
                      ('coefficients',[[True,0,1]]+box[1:]),
                      ('forward edge',box[:1]+[[1,1,2]]+box[1:])]:
        try:integral(lines)
        except ValueError as e:
            need(str(e)==tag,(tag,e.args))
            bad.append(tag)
        else:raise ValueError(('accepted',tag))
    return bad

def check(name):
    need(name in FILES,'filename')
    raw=(H/name).read_bytes()
    d=json.loads(raw)
    rows=d['lines']
    kind=d['source']
    need(kind in ('compact','dense') and name==kind+str(d['version'])+'.json','identifier')
    need(len(rows)==d['count'] and d['level']==(1 if kind=='compact' else 96),'count and level')
    lines=[r[0] for r in rows]
    lo,hi=integral(lines,kind=='compact')
    inherited_rows=inherited(kind,rows)
    return dict(status='PASS',sha256=sha256(raw).hexdigest(),count=len(lines),
                all_pairs=kind=='compact',inherited=inherited_rows,
                lo=lo,hi=hi,unit=2*UNIT,rejected=controls())

if __name__=='__main__':
    need(len(sys.argv)==2,'one filename')
    print(json.dumps(check(sys.argv[1]),sort_keys=True))
