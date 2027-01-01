"""Right support data for the two-contact comparison."""
from pathlib import Path
from fractions import Fraction as F
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from transfer74 import D,Dprime,I,N,add,dot,half,iv,lower,middle,pos,r,require,rot,span,sq,sy,upper,intersections
from ordinary74 import k,w


class Design:
    def __init__(self, limit="120"):
        self.step=".0001"
        self.limit=limit
        self.drop=".56"
        self.charge=".83"
        self.cutoff=".0165" if limit=="120" else ".0195"
        self.hs=".39253"
        self.parts={
            "120":[["0","120"],[".28413","62.669"],[".31307","57.227"],[".35982","50.408"],[".40594","45.029"],[".44885","40.998"],[".86978","7.483"],[".99613","3.361"],[".99892","3.2722"]],
            "156":[["0","156"],[".19556","85.036"],[".23674","72.722"],[".29347","60.476"],[".35625","50.676"],[".41551","44.042"],[".45453","40.546"],[".86978","7.483"],[".99613","3.361"],[".99892","3.2722"]]
        }[limit]
        self.bands=[["0",".005",self.hs],[".005",".0075",".27"],[".0075",".0108",".165"],[".0108",str(F(self.step)*F(limit)),".13"]]
        self.split=".056"
        self.rotation=".39403"
        self.taper="0"
        self.vshift=".001"
        self.boost="3.08"
        self.pad="0"
        self.debit="13"
        require(F(".0108")<F(self.step)*F(limit)<=F(".0156"),"reach")

    def pieces(self):
        return [(iv(x),iv(y))for x,y in self.parts]

    def joins(self):
        end=iv(".157")/(1-sq(iv(".157"))).root()
        pieces=self.pieces()
        return intersections(pieces,end,require)

    def low_price(self,a,B):
        e=iv(self.step)
        Dlow=2*a-2*B-iv(self.split)
        base=iv(0)
        for x,height,slope in self.points():
            base=upper(base,height+(slope-B/e)*x)
        rate=lower(iv(1),base+iv(".751")*e/sq(Dlow))
        return e*pos(iv(".751")*sq(rate/Dlow)-iv(self.pad))

    def points(self):
        return [(x,h,m)for x,h,m,_,_ in self.joins()]+[(iv(".157")/(1-sq(iv(".157"))).root(),*self.pieces()[-1])]


def output(fn):
    import json
    print(json.dumps(fn(Design()),indent=2))
