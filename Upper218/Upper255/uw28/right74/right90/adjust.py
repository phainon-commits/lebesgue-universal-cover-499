"""Recheck a lowered right profile with its original interval kernel.

The unmodified kernels and tables are retained for audit.
--scalar skips all three subdivision loops and cannot certify the full profile.
"""
import importlib
import json
from fractions import Fraction as F
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

LAST = {150:3240,165:3231,180:3223,195:3215,210:3207,225:3199,240:3192,
        255:3184,270:3177,285:3170,300:3163}


def require(ok, tag):
    if not ok:
        raise ValueError(tag)


def adjusted(n, rows):
    require(n in LAST, "step")
    require(len(rows)==10 and F(rows[-2][1])==F("3.35")
            and F(rows[-1][1])==F("3.25"), "parent")
    pieces=[list(t) for t in rows]
    for k,j in ((-1,0),(-2,100)):
        d=LAST[n]+j
        pieces[k][1]=f"{d//1000}.{d%1000:03d}"
    return pieces


def price(rows, x):
    return min(F(h)+F(p)*x for h,p in rows)


def profile(n, rows, original):
    require(rows==adjusted(n,original), "new profile")
    ps=[(F(h),F(p)) for h,p in rows]
    require(all(F(h)==H and P<=F(p) for (H,P),(h,p) in zip(ps,original)), "dominance")
    xs=[(g-h)/(p-q) for (h,p),(g,q) in zip(ps,ps[1:])]
    require(0<xs[0] and all(x<y for x,y in zip(xs,xs[1:])) and xs[-1]<F(".15"), "order")
    for x in xs:
        require(price(rows,x)<=price(original,x), "breakpoint")
    return list(map(str,xs))


def run(n, scalar=False):
    require(n in LAST, "step")
    mod=importlib.import_module("right%d"%n)
    D=getattr(mod,"Design%d"%n)
    orig=mod.PROFILE
    rows=adjusted(n,orig)
    c=D(dict(parts=rows))
    require(F(c.step)==F(n,10**6) and c.parts==rows, "selection")
    xs=profile(n,c.parts,orig)
    reject=[]
    for variant in (orig,orig[:-1]+rows[-1:],rows[:-1]+orig[-1:]):
        try:
            profile(n,variant,orig)
        except ValueError as err:
            require(str(err)=="new profile", "wrong rejection")
            reject.append(str(err))
        else:
            raise ValueError("negative control")
    checks=dict(compare=mod.compare(c),simple=mod.simple(c),small=mod.small(c,scalar),
                ordinary=mod.ordinary(c,scalar),transfer=mod.transfer(c,scalar))
    if not scalar:
        for tag in ("small","ordinary","transfer"):
            require(checks[tag]["status"]=="PASS",tag)
    require(rows==c.parts==adjusted(n,orig),"immutable")
    return dict(status="SCALAR" if scalar else "PASS",step=c.step,pieces=c.parts,
                contact=mod.RESERVE,checks=checks,breakpoints=xs,rejected=reject)


if __name__=="__main__":
    require(len(sys.argv) in (2,3) and sys.argv[2:] in ([],["--scalar"]),"arguments")
    print(json.dumps(run(int(sys.argv[1]),len(sys.argv)==3),indent=2))
