"""Strict verification of a seventh trial on selected sub-boxes only."""
from patch import *
from addcore import kernel
class Extended(Engine):
    def __init__(self,name='extra'):
        check(Path('core7.h').read_bytes()==kernel(),'kernel variant')
        super().__init__(name)
        lib=self.lib
        lib.augmented.argtypes=[ct.c_char_p,ct.c_int,IntP,I,IntP]
        self.v=(I*56)()
    def more(self,index):
        bb=bodies()
        check(type(index) is int and 4<=index<len(bb),'extra trial')
        pts,g,s=bb[index]
        n=len(pts)
        check(self.lib.put(6,n,(I*(2*n))(*itertools.chain.from_iterable(pts)),(I*n)(*g))==1)
        self.types=self.types[:14]+[(1,s['div'],52),(0,s['lim'],48),(0,s['lim'],49)]
        self.prev=self.prev[:14]+[None]*3
        self.extra=index
    def test(self,box,data,goal):
        check(len(box)==17 and 0<len(data)<=34000)
        self.update(box)
        code=self.lib.augmented(data,len(data),self.v,goal,self.out)
        if code<0:raise ValueError(('extended',code))
        if code==0:return 0
        return self.out[0]
def longer(box):return box+[(0,32,0,0)]*3

class StrongReplay(Replay):
    def __init__(self,level):
        super().__init__(level)
        self.seven=Extended()
        self.seen=collections.Counter()
    def sub(self,tree,box,src,i,k,depth=0):
        check(type(tree) is list and len(tree)>0 and depth<=60)
        op=tree[0]
        if op=='T':
            check(len(tree)==3 and len(box)==14)
            self.seven.bind(self.table[i])
            self.seven.more(tree[1])
            self.seen[tree[1]]+=1
            self.sub(tree[2],longer(box),src,i,k,depth+1)
        elif op=='A':
            check(len(tree)==2 and len(box)==17)
            data=bytes.fromhex(tree[1])
            v=self.seven.test(box,data,self.goal)
            check(v>self.goal,('seventh threshold',i,k,depth,v))
            if v<self.least:self.least=v;self.where=[i,k,depth]
            self.counts['W']+=1
            self.counts['seventh']+=1
        elif type(op) is int and op>=14:
            check(len(tree)==3 and len(box)==17 and 14<=op<17)
            self.counts['split']+=1
            a,b=bisect_box(box,op)
            self.sub(tree[1],a,src,i,k,depth+1)
            self.sub(tree[2],b,src,i,k,depth+1)
        elif op in ('W','D','L'):super().sub(tree,box[:14],src,i,k,depth)
        else:super().sub(tree,box,src,i,k,depth)

if __name__=='__main__':
    r=StrongReplay(int(sys.argv[3]))
    r.run(Path(sys.argv[1]),Path(sys.argv[2]))
    print('extensions',dict(r.seen),file=sys.stderr)
