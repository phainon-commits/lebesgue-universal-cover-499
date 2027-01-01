"""Same angular proof using the actual local derivative H, pivot=.00659."""
from pathlib import Path
import sys,json
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import endpoint214 as x

def verify(upper):
    c,e=x.get(upper)
    M=x.build(c,'.00659')
    static=x.screen(c,e,M)
    A,dynamic=x.shifted(c,M)
    report=x.scan(c,M,A,local=True)
    report.update(checks=[len(static),len(dynamic)],line=x.integer(c,M),
                  Y=M.Y.rep(),static_cut=static['static cut'])
    return report

if __name__=='__main__':
    upper=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else next(
        (HERE.parents[2]/'outputs').glob('Lebesgue-*499*41249*/Upper255'))
    print(json.dumps(verify(upper),sort_keys=True))
