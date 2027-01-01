/* One additional test. The ordinary six tests comprise the base cycle.
   A convex combination of a new point and the two endpoints of a bridge
   may replace the bridge without changing its angular sector. */
#include "core7.h"
#define DEN 1024
static i64 part(i64 lo,i64 width){
    if(lo>0)return 0;
    i128 a=1-(i128)lo*DEN/width;
    return a>4096*DEN?4096*DEN:(i64)a;
}

static i64 guaranteed(Aff *x,Aff *z){
    i64 t=area(x->p[0],z->p[0])-256;
    EACH(a,5)EACH(b,5)if(a||b)t-=ab(area(x->p[a],z->p[b]));
    return t;
}
static i64 amplitude(Aff *x,Aff *y,Aff *z){
    i64 width=guaranteed(x,z),f=guaranteed(x,y),g=guaranteed(y,z);
    if(width<=0)return 0;
    return DEN+part(f,width)+part(g,width);
}
static void accumulate_edge(Aff *x,Aff *z,i64 w,i64 r){
    EACH(a,5)EACH(b,5){
        i64 t=(i64)(((i128)area(x->p[a],z->p[b])*DEN)/r);
        if(a&&b)plus(loc(x->slot,a),loc(z->slot,b),w,t);
        else if(a)lin[loc(x->slot,a)]+=(i128)w*t;
        else if(b)lin[loc(z->slot,b)]+=(i128)w*t;
        else constant+=(i128)w*t;
    }
}
static int aug_multi(int m,const u8 *data,i64 w,const Pose *poses,int n){
    EACH(a,m)ENSURE((u16(data+4*a)>>11)<6);
    gain=0;
    int ok=readpoly(m,data,w,poses);
    if(ok!=1)return ok;
    data+=4*m;
    int prev=-1;
    EACH(i,n){
        int edge=data[3*i],point=(int)u16(data+3*i+1);
        ENSURE(edge>prev&&edge<m&&point<tab[6].len);
        Aff *x=last+edge,*z=first+(edge+1==m?0:edge+1);
        Aff y;posepoint(&y,6,point,poses);
        i64 r=amplitude(x,&y,z);
        if(r<DEN||r>4096*DEN)return 0;
        accumulate_edge(x,&y,w,r);
        accumulate_edge(&y,z,w,r);
        accumulate_edge(x,z,-w,r);
        constant-=(i128)1024*w;
        prev=edge;
    }
    return 1;
}
/* Every column has one base polygon followed by an increasing list
   of distinct bridges and a sample for each of them. */
EX int augmented(const u8*data,int length,const Pose*poses,i64 goal,i64*out){
    ENSURE(length>0&&length<=45000&&data[0]>0&&data[0]<=96);
    int p=1,n=data[0];
    u64 total=0;
    constant=0;
    EACH(i,D){
        lin[i]=0;
        for(int j=0;j<i;++j)quad[j][i]=0;
    }
    EACH(z,n){
        ENSURE(p+6<=length);
        i64 w=load4(data+p);
        int m=data[p+4],r=data[p+5];
        p+=6;
        ENSURE(w>0&&m>=2&&m<=RUNS&&r<=m&&p+4*m+3*r<=length);
        int ok=aug_multi(m,data+p,w,poses,r);
        if(ok!=1)return ok;
        total+=(u64)w;
        p+=4*m+3*r;
    }
    ENSURE(p==length);
    return certify(total,goal,out);
}
