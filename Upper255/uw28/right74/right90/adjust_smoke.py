"""Small profile checks only. Does not enter an adaptive interval loop."""
from hashlib import sha256
import json
from pathlib import Path
import sys

here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
from adjust import LAST,run,require


def smoke():
    cases=[]
    for n in LAST:
        report=run(n,True)
        require(report["status"]=="SCALAR","unexpected mode")
        counts={key:len(values) for key,values in report["checks"].items()}
        cases.append(dict(step=report["step"],pieces=report["pieces"][-2:],
            checks=counts,negative=report["rejected"],
            kernel=sha256((here/("right%d.py"%n)).read_bytes()).hexdigest(),
            record=sha256(json.dumps(report,sort_keys=True).encode("ascii")).hexdigest()))
    return dict(status="SCALAR",omitted=["small loop","ordinary loop","transfer loop"],cases=cases)


if __name__=="__main__":
    require(not sys.argv[1:],"no arguments")
    print(json.dumps(smoke(),indent=2))
