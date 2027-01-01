"""Integer bounds and report joins shared by export and acceptance."""

from fractions import Fraction as F
from hashlib import file_digest, sha256
import json
from pathlib import Path

from guard66 import need


LEVEL = 838850
GUARD = 839083
DEN = 1<<56
SCALE = 10**6
RHO = F(1441,20000)
K2 = F(8390831,10**7)
DOMAIN = 'f2070928b27abbf47914b42616c95200bd1b72deb307df1422796c2ed982ee37'
COUNTS = [8488743,13906,365,8474527,32640918]


def read(path):
    return json.loads(Path(path).read_bytes())


def sha(path):
    with Path(path).open('rb') as stream:
        return file_digest(stream,'sha256').hexdigest()


def encode(value):
    return (json.dumps(value,sort_keys=True,separators=(',',':'))+'\n').encode()


def digest(value):
    return sha256(encode(value)).hexdigest()


def cap(n,level=LEVEL,guard=GUARD):
    need(type(n) is int and 838300<level<=guard<=GUARD and (DEN*level)%SCALE
         and level*DEN<n*SCALE and n<=guard*DEN//SCALE+1 and F(n,DEN)<K2,
         ('strict target, screening or geometric cap',level,guard,n))
    return n


def cutoff(report):
    need(report['proved'] is True and F(report['rho'])==RHO and F(report['target'])==K2
         and report['sample_points']==2819 and report['anchors']==13
         and report['finer_anchors']==[0,1,2,3,4] and report['intervals']==['shadow']*12,
         'replay the full anchored K2 certificate')
    return cap(GUARD*DEN//SCALE+1,GUARD)


def compare(audit, main, walk, direct, compiled):
    """Publish the assembled exact numerator, checked by both kernels."""
    n = cap(main['verified_numerator'])
    need(main['domain']==audit['cert']==DOMAIN and main['target']==walk['target']==LEVEL
         and main['twice_den']==direct['denominator']==DEN and main['verified_numerator']==walk['verified_numerator']
         and main['verified_numerator']==min(main['raw_min'],main['min_patch'])
         and direct['numerator']==n,
         'both arithmetic paths must verify the published numerator')
    need(audit['counts']==direct['counts']==COUNTS and len(audit['blocks'])==55 and audit['unresolved']==0
         and direct['full'] is True and direct['sample'] is None and direct['library']==compiled
         and walk['blocks']==list(range(55)) and walk['guard']==GUARD and walk['numerical_replay'] is True
         and walk['production_report_matches'] is True and walk['audit_digest']==main['audit_digest'],
         'incomplete independent bound or different raw audit')
    counts = walk['counts']
    proof = direct['proof']
    need(counts.get('A',0)==0 and direct['extra']==walk['additional']==main['additional']
         and all(proof.get(tag,0)==counts.get(tag,0) for tag in ('split','B','W','D','link'))
         and proof.get('extended',0)==sum(main['case_counts'].values())
         and proof.get('reused',0)==sum(main['twin_counts'].values()),
         'independent tree/proof accounting differs')
    need(main['strict_1e14']==(10**14*n-1)//DEN, 'different exact decimal floor')
    return dict(numerator=n,denominator=DEN,strict_1e14=(10**14*n-1)//DEN,
                actual_primary=n,numerical_proof_rows=main['additional'],target=LEVEL,guard=GUARD)
