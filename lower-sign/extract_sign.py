"""Local, one-way extraction of the two public polynomial inputs.

No package paths, raw witness records, or local file names are exported.
The expected digest identifies the completed sign report. The emitted bytes
can be checked again with --check when the full report is locally available.
"""
from pathlib import Path
from hashlib import sha256
from argparse import ArgumentParser
import json

ROOT=Path(__file__).resolve().parent
PIN="dee378cb7a9d2297666219257c9c29e420ab215560c868ba754dc9e96969de88"

def need(p,s):
    if not p:
        raise ValueError(s)

def extract(file):
    raw=file.read_bytes()
    need(sha256(raw).hexdigest()==PIN,'report digest')
    doc=json.loads(raw)
    need(doc['status']=='PASS' and doc['total_assignments']==4210688,'report')
    cases={}
    for case,name in [('minimum on patch','patch'),('minimum retained','retained')]:
        row=doc['checked_cases'][case]
        walk=row['exhaustive']
        need(row['reference_minimum']==walk['minimum'] and case==row['case'],'reference')
        part={k:row[k] for k in ('coefficients','divisor','total_weight','requested_numerator',
                                  'remainder','python_numerator','surplus')}
        part.update({k:walk[k] for k in ('minimum','argmin_negative_mask','dimension')})
        cases[name]=part
    data=dict(source_sha256=PIN,cases=cases)
    return (json.dumps(data,sort_keys=True,indent=2)+'\n').encode('ascii')

def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('report',type=Path)
    p.add_argument('--check',action='store_true')
    a=p.parse_args()
    output=ROOT/'two_cases.json'
    data=extract(a.report)
    if not a.check:
        with output.open('xb') as f:
            f.write(data)
    need(data==output.read_bytes(),'different input')
    print('SIGN INPUT',len(data),sha256(data).hexdigest())

if __name__=='__main__':
    main()
