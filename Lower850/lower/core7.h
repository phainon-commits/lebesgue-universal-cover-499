/* Pure fixed-point operations. No files, system calls or allocation. */
typedef unsigned char u8;
typedef unsigned int u32;
typedef unsigned long long u64;
typedef long long i64;
typedef __int128 i128;
typedef unsigned __int128 u128;
#ifdef _WIN32
#define EX __declspec(dllexport)
int entry(void *module,u32 reason,void*reserved){(void)module;(void)reason;(void)reserved;return 1;}
#else
#define EX __attribute__((visibility("default")))
#endif
#define B 55
#define Q ((i64)1<<B)


#define D 28
#define M 7
#define MAXN 1536
#define RUNS 64
#define ENSURE(test) do {if(!(test))return -__LINE__;}while(0)
#define EACH(i,n) for(int i=0;i<(n);++i)
static i64 ab(i64 x){return x<0?-x:x;}
static i128 abw(i128 x){return x<0?-x:x;}
static i64 sqmul(i64 a,i64 b){return (i64)(((i128)a*b)>>B);}
typedef struct {i64 x,y;} P;
typedef struct {i64 x,y,h,k,c,s,d,e;} Pose;
typedef struct {P v[MAXN];i64 sector[MAXN+1],gain[MAXN+1];int len;} Body;
static Body tab[M];
static P sub(P a,P b){return (P){a.x-b.x,a.y-b.y};}
static P add(P a,P b){return (P){a.x+b.x,a.y+b.y};}
static P mul(i64 k,P a){return (P){sqmul(k,a.x),sqmul(k,a.y)};}
static i128 det(P a,P b){return (i128)a.x*b.y-(i128)a.y*b.x;}
static i64 area(P a,P b){return (i64)(det(a,b)>>B);}
static P turn(P a,i64 c,i64 s){
    return (P){(i64)(((i128)c*a.x-(i128)s*a.y)>>B),(i64)(((i128)c*a.y+(i128)s*a.x)>>B)};
}
EX int put(int i,int n,const P*v,const i64*bonus){
    ENSURE(i>=0&&i<M&&n>1&&n<=MAXN);
    Body *a=tab+i;
    a->len=n;
    a->sector[0]=a->gain[0]=0;
    EACH(j,n){
        ENSURE(v[j].x>-Q&&v[j].x<Q&&v[j].y>-Q&&v[j].y<Q);
        ENSURE(bonus[j]>=0&&bonus[j]<Q/1000);
        a->v[j]=v[j];
    }
    EACH(j,n){
        i64 t=area(v[j],v[(j+1)%n]);
        ENSURE(t>0&&t<Q/20);
        a->sector[j+1]=a->sector[j]+t+bonus[j];
        a->gain[j+1]=a->gain[j]+bonus[j];
        ENSURE(a->sector[j+1]<3*Q);
    }
    return 1;
}
/* A point is c + u*x + v*y + t*X + w*Y, each scalar in [-1,1].
   x,y are independent translation errors. X spans cos, Y spans sin. */
typedef struct {P p[5]; P ref; int slot;} Aff;
static void posepoint(Aff *a,int slot,int j,const Pose *poses){
    Pose t=poses[slot];
    P r=turn(tab[slot].v[j],t.c,t.s);
    a->slot=slot;
    a->p[1]=(P){t.h,0};
    a->p[2]=(P){0,t.k};
    a->p[3]=mul(t.d,r);
    a->p[4]=mul(t.e,(P){-r.y,r.x});
    a->ref=add((P){t.x,t.y},r);
    a->p[0]=sub(a->ref,a->p[3]);
}
static int below(P p){return p.y<0||(p.y==0&&p.x<0);}
static int wrap(P a,P b){
    int i=below(a),j=below(b);
    return i==j?det(a,b)<0:i>j;
}
static i128 constant,lin[D],quad[D][D];
static Aff first[RUNS],last[RUNS];
static i64 gain;
static int loc(int i,int j){return 4*i+j-1;}
static void plus(int i,int j,i64 w,i64 term){
    if(i<j)quad[i][j]+=(i128)w*term;
    else quad[j][i]+=(i128)w*term;
}

static i64 u16(const u8*p){return (i64)p[0]+256*(i64)p[1];}
static i64 load4(const u8*p){return u16(p)+(u16(p+2)<<16);}
static int readpoly(int m,const u8 *data,i64 w,const Pose *poses){
    int turns=0;
    i64 base=0;
    EACH(z,m){
        int a=(int)u16(data+4*z),i=a>>11,start=a&2047,stop=(int)u16(data+4*z+2);
        ENSURE(i<M&&start<tab[i].len&&stop<tab[i].len);
        Body *b=tab+i;
        Aff *x=first+z,*y=last+z;
        posepoint(x,i,start,poses);
        posepoint(y,i,stop,poses);
        if(start!=stop){
            turns+=wrap(x->ref,y->ref);
            base+=b->sector[stop]-b->sector[start]+(stop<start?b->sector[b->len]:0);
            gain+=b->gain[stop]-b->gain[start]+(stop<start?b->gain[b->len]:0);
            if(i){
                P t={poses[i].x,poses[i].y}, delta=sub(y->p[0],x->p[0]);
                base+=area(t,delta);
                for(int j=1;j<=2;++j)lin[loc(i,j)]+=(i128)w*area(x->p[j],delta);
                for(int j=3;j<=4;++j){
                    P d=sub(y->p[j],x->p[j]);
                    lin[loc(i,j)]+=(i128)w*area(t,d);
                    for(int k=1;k<=2;++k)plus(loc(i,k),loc(i,j),w,area(x->p[k],d));
                }
            }
        }
        ENSURE(ab(base)<8*Q);
    }
    EACH(z,m){
        Aff *x=last+z,*y=first+(z+1==m?0:z+1);
        int a=x->slot,b=y->slot;
        ENSURE(a!=b);
        turns+=wrap(x->ref,y->ref);
        i64 ctr=area(x->p[0],y->p[0]),rad=0;
        base+=ctr;
        if(a)for(int i=1;i<=(a==1?2:4);++i){
            i64 t=area(x->p[i],y->p[0]);
            lin[loc(a,i)]+=(i128)w*t;
            rad+=ab(t);
            if(b)for(int j=1;j<=(b==1?2:4);++j){
                t=area(x->p[i],y->p[j]);
                rad+=ab(t);
                plus(loc(a,i),loc(b,j),w,t);
            }
        }
        if(b)for(int j=1;j<=(b==1?2:4);++j){
            i64 t=area(x->p[0],y->p[j]);
            lin[loc(b,j)]+=(i128)w*t;
            rad+=ab(t);
        }
        if(ctr<=rad+256)return 0;
    }
    if(turns!=1)return 0;
    constant+=(i128)w*(base-256*m);
    return 1;
}

/* Sign minimization.  A positive requested margin permits early exit,
   otherwise the actual minimum (after downward rounding) is returned. */
static i64 H[D][D],G[D+1][D],R[D+1][D];
static int active[D];
static i64 minsign(int n,i64 c,i64 edges,i64 goal){
    if(!n)return c;
    i64 *g=G[n],*r=R[n];
    int fix=-1,choice=-1;
    i64 h=-1,rank=-1,lo=c-edges;
    EACH(k,n){
        int j=active[k];
        i64 t=ab(g[j]);
        lo-=t;
        if(t>=r[j]){
            if(t>h){fix=k;h=t;}
        }else if(r[j]>rank){choice=k;rank=r[j];}
    }
    if(lo>=goal)return lo;
    int ix=fix>=0?fix:choice;
    int i=active[ix],lastid=active[n-1];
    active[ix]=lastid;
    int sg=g[i]>0?-1:1;
    EACH(k,n-1){
        int j=active[k];
        R[n-1][j]=r[j]-ab(H[i][j]);
        G[n-1][j]=g[j]+sg*H[i][j];
    }
    i64 result=minsign(n-1,c-ab(g[i]),edges-r[i],goal);
    if(fix<0){
        EACH(k,n-1){
            int j=active[k];
            G[n-1][j]=g[j]-sg*H[i][j];
        }
        i64 alt=minsign(n-1,c+ab(g[i]),edges-r[i],result<goal?result:goal);
        if(alt<result)result=alt;
    }
    active[ix]=i;
    active[n-1]=lastid;
    return result;
}
static int certify(u64 w,i64 goal,i64 *out){
    /* Divide by a single power of 2.  Pay one unit for each coefficient. */
    int k=0;
    while(((u64)1<<k)<w)++k;
    i128 checkval=abw(constant)>>k;
    EACH(i,D){
        checkval+=abw(lin[i])>>k;
        for(int j=0;j<i;++j)checkval+=abw(quad[j][i])>>k;
    }
    ENSURE(checkval < ((i128)1<<61));
    i64 c=(i64)(constant>>k)-D*(D+1)/2;
    i64 edges=0;
    EACH(i,D){
        G[D][i]=(i64)(lin[i]>>k);
        R[D][i]=0;
        active[i]=i;
        for(int j=0;j<i;++j){
            i64 v=(i64)(quad[j][i]>>k);
            H[i][j]=H[j][i]=v;
            edges+=ab(v);
            R[D][i]+=ab(v);
            R[D][j]+=ab(v);
        }
    }
    i64 bound=minsign(D,c,edges,(i64)(((i128)goal*w)>>k)+1);
    if(bound<0)bound=0;
    *out=(i64)(((i128)bound<<k)/w);
    return 1;
}

EX int calc(const u8*data,int length,const Pose*poses,i64 goal,i64*out){
    ENSURE(length>0&&length<=16800&&data[0]>32&&data[0]<=96);
    int p=1,n=data[0]-32;
    i128 bonus=0;
    u64 total=0;
    constant=0;
    EACH(i,D){
        lin[i]=0;
        for(int j=0;j<i;++j)quad[j][i]=0;
    }
    EACH(z,n){
        ENSURE(p+(n>1?5:1)<=length);
        int m=data[p++];
        ENSURE(m>=2&&m<=RUNS);
        i64 w=1;
        if(n>1){w=load4(data+p);p+=4;}
        ENSURE(w>0&&p+4*m<=length);
        gain=0;
        int val=readpoly(m,data+p,w,poses);
        if(val<=0)return val;
        bonus+=(i128)w*gain;
        total+=w;
        p+=4*m;
    }
    ENSURE(p==length);
    out[1]=(i64)(bonus/total);
    return certify(total,goal,out);
}
