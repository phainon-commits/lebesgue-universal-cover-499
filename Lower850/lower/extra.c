/* One additional test. The ordinary six tests comprise the base cycle.
   A convex combination of a new point and the two endpoints of a bridge
   may replace the bridge without changing its angular sector. */
#include "core7.h"

static i64 guaranteed(Aff *x,Aff *z){
    i64 t=area(x->p[0],z->p[0])-256;
    EACH(a,5)EACH(b,5)if(a||b)t-=ab(area(x->p[a],z->p[b]));
    return t;
}
static i64 amplitude(Aff *x,Aff *y,Aff *z){
    i64 width=guaranteed(x,z),f=guaranteed(x,y),g=guaranteed(y,z);
    if(width<=0)return 0;
    return 1+(f<=0?1+(-f)/width:0)+(g<=0?1+(-g)/width:0);
}
static void accumulate_edge(Aff *x,Aff *z,i64 w,i64 r){
    EACH(a,5)EACH(b,5){
        i64 t=area(x->p[a],z->p[b])/r;
        if(a&&b)plus(loc(x->slot,a),loc(z->slot,b),w,t);
        else if(a)lin[loc(x->slot,a)]+=(i128)w*t;
        else if(b)lin[loc(z->slot,b)]+=(i128)w*t;
        else constant+=(i128)w*t;
    }
}
static int aug(int m,const u8 *data,i64 w,const Pose *poses,int edge,int point){
    EACH(a,m)ENSURE((u16(data+4*a)>>11)<6);
    gain=0;
    int ok=readpoly(m,data,w,poses);
    if(ok!=1)return ok;
    if(edge==255){ENSURE(point==0);return 1;}
    ENSURE(edge>=0&&edge<m&&point>=0&&point<tab[6].len);
    Aff *x=last+edge,*z=first+(edge+1==m?0:edge+1);
    Aff y;posepoint(&y,6,point,poses);
    i64 r=amplitude(x,&y,z);
    if(r<1||r>4096)return 0;
    accumulate_edge(x,&y,w,r);
    accumulate_edge(&y,z,w,r);
    accumulate_edge(x,z,-w,r);
    constant-=(i128)1024*w;
    return 1;
}
/* n multicolumns, each given by (weight u32, runs u8, bridge u8,
   sample u16, encoded runs). */
EX int augmented(const u8*data,int length,const Pose*poses,i64 goal,i64*out){
    ENSURE(length>0&&length<=34000&&data[0]>0&&data[0]<=96);
    int p=1,n=data[0];
    u64 total=0;
    constant=0;
    EACH(i,D){
        lin[i]=0;
        for(int j=0;j<i;++j)quad[j][i]=0;
    }
    EACH(z,n){
        ENSURE(p+8<=length);
        i64 w=load4(data+p);
        int m=data[p+4],e=data[p+5],j=(int)u16(data+p+6);
        p+=8;
        ENSURE(w>0&&m>=2&&m<=RUNS&&p+4*m<=length);
        int ok=aug(m,data+p,w,poses,e,j);
        if(ok!=1)return ok;
        total+=(u64)w;
        p+=4*m;
    }
    ENSURE(p==length);
    return certify(total,goal,out);
}
