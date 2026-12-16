typedef unsigned long u;
typedef struct {u *a; u len;} Slice;
extern void *memset(void*,int,u),*memcpy(void*,const void*,u);
extern int printf(const char*,...),memcmp(const void*,const void*,u);
extern void exit(int);
enum {W=3200, N=1024};
u scratch[64],out[2][N*W+24] __attribute__((aligned(64))),work[4*W],pad[4*W],weights[520],expected[2][260];
void fault(void){printf("unexpected failure branch\n");exit(12);}
void unaligned(void *d,void *s,u n){memcpy(d,s,n);}
void fill(u *p,u n,u start){for(u i=0;i<n;i++)p[i]=start*2938117UL+i*1320721UL;}
void table(void *ctx,void *tmp,u *p,u n,u seg,u r){fill(p,n,seg*4096+r);}
void fold(void *ctx,u *p,u n,u seg,u r){fill(p,n,seg*4096+r);}
Slice layer(void *ctx,u seg,u k,void *tmp){return (Slice){(u*)(1+seg*4096+k),12800};}
void rows(void *ctx,u src,u *dst){fill(dst,6400,src);}
void acc(void *ctx,u *res,Slice *s,u idx,u b){
 u v=b;
 for(u r=0;r<4;r++){
   if(s[r].len!=3200)fault();
   for(u j=0;j<3200;j++)v=257*v+s[r].a[j];
 }
 if(idx>=260)fault();
 res[idx]^=v;
}
typedef void (*Task)(void**,u*,u*,u,u);
typedef void (*Fold)(void**,u*,u);
extern void old612(void**,u*,u*,u,u), old619(void**,u*,u*,u,u), old623(void**,u*,u*,u,u);
extern void new612(void**,u*,u*,u,u), new619(void**,u*,u*,u,u), new623(void**,u*,u*,u,u);
extern void old683(void**,u*,u), new683(void**,u*,u);
Task test[2][3]={{old612,old619,old623},{new612,new619,new623}};
Fold forks[2]={old683,new683};
int check(int path,u live,u segs,u off,u width){
 u tasks=(live+width-1)/width, count=segs*tasks;
 u ids[4]={1,7,2,3}, mock[4]={0,(u)ids,segs,0}, state[12]={0}, a=0;
 u src[2]={(u)&a,(u)mock},eq[3]={0,(u)weights,count}, len=sizeof(out[0]);
 for(int v=0;v<2;v++){
  memset(out[v],0x44,len);
  memset(expected[v],0,sizeof(expected[v]));
  memset(work,0x20+v,sizeof(work));
  u *dest=out[v]+off+8;
  state[10]=(u)work; state[11]=4*W;
  void *x[]={&tasks,&live,&width,src,pad,(void*) (segs*W),0,eq,&tasks,&dest};
  void *y[]={&tasks,&live,&width,&dest,src,pad,(void*)(segs*W),0,eq,&tasks};
  if(path==3)for(u i=0;i<count;i++)forks[v](y,expected[v],i);
  else for(u i=0;i<count;i+=7)test[v][path](x,state,expected[v],i,i+7<count?i+7:count);
 }
 if(memcmp(out[0],out[1],len)||memcmp(expected[0],expected[1],sizeof(expected[0]))){
  printf("mismatch %d live %lu segs %lu off %lu width %lu\n",path,live,segs,off,width);return 1;
 }
 return 0;
}
int main(){
 for(u i=0;i<260;i++){weights[2*i]=i;weights[2*i+1]=i*17+11;}
 fill(pad,W*4,12345);
 int n=0;
 for(int path=0;path<4;path++){
  printf("starting %d\n",path);
  u cases[][4]={{1024,1,0,4},{514,1,1,4},{254,4,0,4},{390,1,3,4},{386,1,0,4},{2,1,0,2},{391,1,0,4},{389,1,1,4},{1,1,0,1},{3,3,0,4}};
  for(u k=0;k<(path==1?6:10);k++){
    u *t=cases[k]; if(check(path,t[0],t[1],t[2],t[3])) return 1; n++;
  }
 }
 printf("PASS %d differential cases, bytes and weighted row digests\n",n); return 0;
}
