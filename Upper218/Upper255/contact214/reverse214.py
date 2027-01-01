"""LEFT255V singleton supports with the constrained reverse estimate.
verify(upper) returns {i: z}, strictly for ell=i/2000. No search.
"""
import sys, json
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from point214 import UNIT, SCALE, ARC, api, baseline, lookup, require

def load():
    return json.loads((HERE/'reverse214.json').read_bytes())

def reverse(a, M, l, z):
    """Test the margin in LEFT255V section 2.3 with its true c retained."""
    cs = M.Da - a.iv(z)/UNIT
    u = a.iv('.141346') - cs
    if u.h<=0:
        return True
    require(u.l>0 and l.l>0 and (1-l*u).l>0, 'projection range')
    m = a.add(a.mul((1-a.sq(l)).root(),a.w),a.mul(l,a.k))
    A = a.dot(M.nS, m)
    C = M.sd + M.Bc - l*A
    R = l*a.sq(a.dot(M.nS, a.rot(m)))
    require(A.l>0 and C.l>0, 'projection orientation')
    if (a.sq(C)*u*(2-l*u)).h < (R*a.sq(1-l*u)).l:
        loss = (R*u*(2-l*u)).root()-C*u
    else:
        loss = R/((a.sq(C)+R*l).root()+C)
    value = (a.dot(M.nS, a.sub(a.add(a.L(cs),m),M.U))
             + M.sd*(M.b0-a.iv('.0174')) + M.Bc*(cs-M.d0) - loss)
    return value.l>0

def verify(upper=None, rows=None, detail=False):
    upper = baseline() if upper is None else Path(upper).resolve()
    if rows is None:
        rows = load()
    require(type(rows) is list and len(rows)==95, 'point count')
    a = api(upper)
    M = a.model()
    a.screen(M)
    out = {}
    for i, row in enumerate(rows, 66):
        require(type(row) is list and len(row)==5 and
                all(type(t) is int for t in row), 'integer point row')
        j, z, *witness = row
        require(j==i, ('point index', i))
        l = a.iv(i)/2000
        beta, omega, dq = (a.iv(Fraction(n,SCALE)) for n in witness)
        f, g = a.cell(M,l,l,beta,omega,dq)
        x, y, small = map(a.fade, (f,g,a.small(M,l,l)))
        right = 360000 if i<80 else 730000
        bound = min(x,y,small,right,610000)
        require(x==y and 0<z<=bound, ('point bound', i))
        require(reverse(a,M,l,z), ('reverse', i))
        require(z==bound or not reverse(a,M,l,z+1), ('unspent unit', i))
        out[i] = (z, x, small, right) if detail else z
    return out

def audit(upper=None):
    upper = baseline() if upper is None else Path(upper).resolve()
    table = verify(upper, detail=True)
    old = json.loads((upper/ARC/'arc218.json').read_bytes())['prices']
    require([r[0] for r in old]==list(range(39,160)), 'parent indices')
    gains = {}
    binding = []
    for i,(z, x, small, right) in table.items():
        v = max(old[i-40][2], old[i-39][1] if i<160 else 0)
        require(v<z, ('point gain', i))
        gains[i] = z-v
        if z<min(x,small,right,610000):
            binding.append(i)
    require(binding==list(range(66,89)), 'binding reverse limits')
    return dict(points=len(table), min_gain=min(gains.values()), max_gain=max(gains.values()),
                reverse=len(binding), checkpoints={i:table[i] for i in [66,80,89,95,100,105,120,135,160]})

if __name__=='__main__':
    print(json.dumps(audit(*sys.argv[1:]),sort_keys=True))
