"""Projection to the common poses of D, R3, R5 and R7."""
from trace import *
BLOCKS=[0,1,2,3,12,13,14,15,17,19,30,36,41,44,49]
def project(box,regs,i):
    e=endpoints(box[:8])
    for j in range(len(regs)-1,i,-1):
        if all(a<=x and y<=b for (a,b),(x,y) in zip(regs[j],e)):
            return j
    return -1
def multiplelevels():
    reg=partition(read_table()[1])
    cuts=[302,303,305,310,320,330,350,375,400]
    stats={}
    for i in BLOCKS:
        a=[0]*len(cuts)
        for k,b,_,box,buf in readweak('pass2',i):
            if project(box,reg,i)>=0:continue
            for j,h in enumerate(cuts):
                if b*10**6<(838000+h)*2*Q:a[j]+=1
        stats[i]=a
        print(i,a,flush=True)
    print(cuts,[sum(v) for v in zip(*stats.values())])
if __name__=='__main__':multiplelevels()
