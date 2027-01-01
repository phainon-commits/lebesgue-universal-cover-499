"""Cross-check the independent area implementation and malformed siblings."""
from direct import *
from io import BytesIO
def main():
    cli=argparse.ArgumentParser()
    cli.add_argument('--source',type=Path,default=L)
    cli.add_argument('--library',type=Path,default=L/('second.dll' if os.name=='nt' else 'second.so'))
    cli.add_argument('--trace',type=Path,default=L/'traces')
    op=cli.parse_args()
    lib=op.library.resolve()
    trace=op.trace.resolve()
    source=op.source.resolve()
    cert=source/'dominio_838300.h8c'
    raw=Path(__file__).with_name('twin-fixture36.json').resolve()
    os.chdir(source)
    sys.path.insert(0,str(source))
    from twin import ReplayTwin, readweak
    from bodies import bodies
    n=838500*Q2//10**6+1
    bb,blocks=table(cert)
    sizes=body_limits(bb)
    second=Second(lib,bodies(),n)
    i=36
    ids=(0,1,2,3)+blocks[i][0]
    second.block(ids)
    k,tree=json.loads(raw.read_bytes())
    require(k==7506 and tree[:2]==['U',4] and ids[4]==17,'fixture')
    _,_,_,box,data=next(r for r in readweak(trace,i,838500) if r[0]==k)
    rejected=[]
    def no(tag,fn):
        try:fn()
        except (ValueError, IndexError, lzma.LZMAError) as exc:
            rejected.append([tag,type(exc).__name__])
            return
        raise ValueError(('unexpected acceptance',tag))
    def primary(t):
        check=ReplayTwin(838500)
        check.e.bind(check.table[i])
        check.sub(t,box,data,i,k)
        return check.least
    def direct(t):
        entry=TwinTraversal(i,[b for _,b in blocks],sizes,ids,second)
        entry.walk(t,tuple(box),data)
        return entry.minimum
    cases=[('old area',['D']),('wrong slot',['U',5,tree[2]]),('full domain',['T',17,tree[2]]),
           ('wrong type',['U',4.,tree[2]]),('nested U',['U',4,tree]),('nested T',['T',8,tree]),
           ('no child',['U',4]),('wrong index',['U',6,tree[2]])]
    record={}
    for title,fn in [('ordinary',primary),('second',direct)]:
        record[title]=fn(tree)
        require(record[title]>=n,'arithmetic fixture')
        for name,w in cases:no(title+' '+name,lambda:fn(w))
        require(fn(tree)==record[title],'positive after negative')
    xz=lzma.compress(b'\x00\x0e\x01\x00\x00\x00\x0f\x02',preset=1)
    def parse(z,u=8):return list(nodes(BytesIO(z),len(z),u))
    require([j for j,_ in parse(xz)]==[0,14,15],'reader')
    no('unfinished input',lambda:parse(xz[:-2]))
    no('extra input',lambda:parse(xz+b'!'))
    no('wrong raw size',lambda:parse(xz,9))
    no('invalid marker',lambda:parse(lzma.compress(b'\x1a',preset=1),1))
    no('malformed patch order',lambda:list(patches(BytesIO(b'[1,0]\n[1,0]\n'))))
    for x,y in [(i,j)for j in (1,2,3,4,5,7,9,11,30)for i in range(j+1)]:
        c,s=sc(x,y);r,t=sc(y-x,y)
        require(abs(c-r)<=2*ERR and abs(s+t)<=2*ERR,'angular parity')
        require(abs(c*c+s*s-S*S)<=S*4*ERR,'unit circle')
    require([sc(j,4) for j in range(5)]==[(S,0),(0,S),(-S,0),(0,-S),(S,0)],'axes')
    print(json.dumps(dict(fixture=[i,k],record=record,rejected=rejected,negative=len(rejected))))
if __name__=='__main__':main()
