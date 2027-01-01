"""Exact signed interval check for the singletons of LEFT255V section 6.
Use verify(Upper255) -> {i: z}.  A key i applies only at ell=i/2000.
The copy of Upper255 must be the certified parent proof.
"""
from pathlib import Path
from fractions import Fraction
import sys, json

HERE = Path(__file__).resolve().parent
ARC = Path('local42/major57/sol74/spin127/advance133')
SCALE = 10**7
UNIT = 10**8
TIERS = ((120,405000),(130,490000),(140,560000),(144,580000),(150,610000))

def require(ok, message):
    if not ok:
        raise ValueError(message)

def baseline():
    [out] = (HERE.parents[2]/'outputs').glob('Lebesgue-*499*41249*/Upper255')
    return out

def api(upper):
    root = (Path(upper).resolve()/ARC)
    sys.path.insert(0, str(root))
    try:
        import arc218 as a
    finally:
        if str(root) in sys.path:
            sys.path.remove(str(root))
    for name in ('arc218', 'entry215'):
        require(Path(sys.modules[name].__file__).resolve()==root/(name+'.py'), 'parent arc')
    require(a.DEN==UNIT, 'price denominator')
    return a

def load():
    return json.loads((HERE/'point214.json').read_bytes())

def verify(upper=None, rows=None, detail=False):
    """Validate every singleton independently. The input consists of
    [i, z, beta_numerator, omega_numerator, d_q_numerator] rows."""
    upper = baseline() if upper is None else Path(upper).resolve()
    if rows is None:
        rows = load()
    require(type(rows) is list and len(rows)==41, 'point count')
    a = api(upper)
    M = a.model()
    a.screen(M)
    out = {}
    for i, row in enumerate(rows, 120):
        require(type(row) is list and len(row)==5 and
                all(type(t) is int for t in row), 'integer point row')
        k, z, *witness = row
        require(k==i, ('point index', i))
        l = a.iv(i)/2000
        beta, omega, dq = (a.iv(Fraction(n, SCALE)) for n in witness)
        f, g = a.cell(M, l, l, beta, omega, dq)
        s = a.small(M, l, l)
        u = a.cap(min(i, 159))
        x, y, small, limit = map(a.fade, (f, g, s, u))
        require(x==y, ('singleton', i))
        cap = max(b for t,b in TIERS if t<=i)
        require(0<limit<=cap<=610000 and 0<z==min(x,y,small,limit), ('point bound', i))
        out[i] = (z, x, small, limit) if detail else z
    return out

def lookup(table, numerator, denominator):
    """Return z in 1e-8 units when certified, None outside the exact grid."""
    require(type(numerator) is int and type(denominator) is int
            and denominator>0, 'rational direction')
    i, rem = divmod(2000*numerator, denominator)
    return None if rem else table.get(i)

def audit(upper=None):
    upper = baseline() if upper is None else Path(upper).resolve()
    table = verify(upper, detail=True)
    old = json.loads((upper/ARC/'arc218.json').read_bytes())['prices']
    require([r[0] for r in old]==list(range(39,160)), 'parent indices')
    gains = {}
    for i,(z, x, small, limit) in table.items():
        v = max(old[i-40][2], old[i-39][1] if i<160 else 0)
        require(v<z, ('point gain', i))
        gains[i] = z-v
    require([i for i,r in table.items() if r[0]==r[3]]==[126,127,128,129], 'binding limits')
    return dict(points=len(table), min_gain=min(gains.values()), max_gain=max(gains.values()),
                binding=[126,127,128,129], checkpoints={i:table[i] for i in range(120,161,10)})

if __name__=='__main__':
    print(json.dumps(audit(*sys.argv[1:]), sort_keys=True))
