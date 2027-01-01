"""Light acceptance and adverse checks for WIDE218, with no polygon generation.
The critical angle and full parent replay belong to the top-level merge.
"""
from pathlib import Path
from hashlib import sha256
import json,sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import audit218 as independent
import wide218 as w
from audit218 import need

def run(upper):
    rejected=[]
    def deny(msg,fn):
        try:
            fn()
        except ValueError as err:
            need(msg in str(err),('wrong rejection',msg,str(err)))
            rejected.append(msg)
        else:
            raise ValueError(('bad witness accepted',msg))
    reports={}
    for use in (False,True):
        first=w.conditional(upper,extended=use,detail=True)
        prices={i:row[0] for i,row in first.items()}
        other=independent.verify(upper,prices,extended=use)
        need(list(first)==list(range(179,201)),'coverage')
        need(all(other['rows'][i][j]>=row[j] for i,row in first.items()
                 for j in range(5)),'individual branch values')
        need(all(row[0]==min(*row[1:],950000) for row in first.values()),'point minimum')
        need(all(r[5]>0 for r in other['rows'].values()),'reverse comparison')
        need(other['extra_positive']==(27374,150),'old positive margins')
        need((other['full'],other['interior'])==(827151,798152),'small B branches')
        reports[use]=(prices,first,other)
    prices,first,other=reports[True]
    legacy,_,oldproof=reports[False]
    need([i for i in prices if prices[i]>legacy[i]]==list(range(194,201)),'endpoint improves')
    need(all(prices[i]==first[i][1] for i in prices),'regular floor')
    need(min((r[2]-r[0],i) for i,r in first.items())==(89,199),'first minimum slack')
    need(min((r[2]-r[0],i) for i,r in other['rows'].items())==(90,199),'independent slack')
    need((prices[179],prices[190],prices[200])==(761505,856550,942524),'checkpoints')
    def edit(i,value,proof=other):
        sample=dict(prices)
        sample[i]=value
        independent.approve(proof,sample)
    # Mutations examined through the same arithmetic admission rule as valid rows.
    deny('price count',lambda:independent.approve(other,{k:v for k,v in prices.items() if k!=179}))
    deny('price domain',lambda:independent.approve(other,{(201 if k==200 else k):v for k,v in prices.items()}))
    deny('price integer',lambda:edit(179,True))
    deny('price integer',lambda:edit(200,950001))
    deny('price integer',lambda:edit(179,-1))
    deny('price exceeds',lambda:edit(179,prices[179]+1))
    deny('price exceeds',lambda:edit(199,prices[199]+1))
    deny('price exceeds',lambda:edit(200,prices[200]+1))
    deny('price exceeds',lambda:independent.approve(oldproof,prices))
    for i in range(194,201):
        deny('price exceeds',lambda i=i:independent.approve(oldproof,{**legacy,i:prices[i]}))
    independent.approve(other,legacy)
    independent.approve(other,{**prices,199:prices[199]-1})
    a=w.x.api(upper)
    M=a.model()
    old=(M.m,a.dot(M.m,M.m).root()+a.dot(M.m,a.L(M.eta)))
    deny('order',lambda:w.interpolate(a,M,178,179,a.iv('.00798'),old))
    deny('oriented supports',lambda:w.interpolate(a,M,200,179,a.iv('.00798'),(a.w,a.iv('.5'))))
    deny('first coefficient',lambda:w.interpolate(a,M,200,179,a.iv('.00798'),
            (a.add(a.w,a.mul(a.iv('.095'),a.k)),a.iv('.5'))))
    sources={n:sha256((HERE/n).read_bytes()).hexdigest() for n in
             ('wide218.py','audit218.py','extra214.py','reverse214.py','point214.py',
              'endpoint214.py','endpoint215.py','test218.py')}
    return dict(status='PASS',legacy_points=len(legacy),points=len(prices),
                independent_rows=other['rows'],first_rows=first,legacy=legacy,
                smallest_extra_positive=other['extra_positive'],
                small=[other['full'],other['interior']],rejected=rejected,sources=sources,
                parent_manifest=sha256((upper/'MANIFEST.sha256').read_bytes()).hexdigest())

if __name__=='__main__':
    upper=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else w.x.baseline()
    result=run(upper)
    if '--full' in sys.argv[2:]:
        print(json.dumps(result,sort_keys=True,indent=2))
    else:
        print(json.dumps(dict(status=result['status'],points=result['points'],
                              old=result['legacy_points'],controls=len(result['rejected']),
                              small=result['small'],positive=result['smallest_extra_positive'])))
