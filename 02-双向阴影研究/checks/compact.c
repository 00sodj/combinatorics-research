/* Exact comparisons for ordered lifts of monotone intersecting sign rules.
   Standard build: clang -std=c11 -O3 compact.c -o compact
   Windows with the Lean toolchain: leanc -std=c11 -DLEAN_CRT -O3 compact.c -o compact.exe
   Arguments: first rank, last rank, optional single p and q.
   No numerical optimizers. Objectives are 128-bit integers. The flow unit is a power of two.
   All capacities round down, and the target rounds up. The final check
   converts each arc back to original units using exact 128-bit arithmetic.
*/
#ifdef LEAN_CRT
typedef unsigned long long size_t;
extern int printf(const char *, ...);
extern int fflush(void *);
extern int atoi(const char *);
extern void *malloc(size_t);
extern void *calloc(size_t,size_t);
extern void free(void *);
extern void exit(int);
extern long clock(void);
#define CLOCKS_PER_SEC 1000
#else
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#endif
#define ENSURE(x) do {if(!(x)){printf("CHECK FAILED at line %d: %s\n",__LINE__,#x);fflush(0);exit(2);}}while(0)
#define LIM 23
#define LEN (2*LIM+4)
#define ROWS ((LIM+1)*(LIM+1))
typedef long long Count;
typedef __int128 Int;
typedef signed char Flag;
static inline Int min2(Int x,Int y){return x<y?x:y;}
static inline int Imin(int x,int y){return x<y?x:y;}
static inline int absI(int x){return x<0?-x:x;}
static inline void *safe(size_t n,size_t w){
  void *ptr=calloc(n,w); ENSURE(ptr); return ptr;
}
static double now(void){return (double)clock()/CLOCKS_PER_SEC;}
static Count C[LEN][LEN];
static Count bin(int n,int k){return (k<0||k>n)?0:C[n][k];}
typedef struct {int a,b;} Row;
typedef struct {Count *all,*both;Flag *fix;} Proj;
static Count *paths[LIM+1][LIM+1], block[LIM+1][LIM+1][LIM+1];
static Proj proj[LIM+1][LIM+1];
static int m,p,q,words;
static Count N;
static long direct,attempt,certified,combined,rounds;
static int max_layer;

/* Independent walk recursion. After each two steps the height is 2h.
   Keep a separate prefix for the signs seen at times 2j-1. */
static void distribute(int d,int j,int z,int l,Count *cur,Count *out){
  if(j==d){
    Count v=0;
    for(int h=0;h<=2*l;h++) v+=cur[h]*bin(2*l,h);
    out[z]=v;
    return;
  }
  Count left[3*LIM+4]={0},right[3*LIM+4]={0};
  const int radius=d-j;
  for(int h=-radius;h<=Imin(2*l+radius,2*m);h++) if(cur[h]){
    Count *low=(h>0?right:left)+LIM;
    Count *high=(h>=0?right:left)+LIM;
    if(h>-LIM)low[h-1]+=cur[h];low[h]+=cur[h];
    high[h]+=cur[h];high[h+1]+=cur[h];
  }
  distribute(d,j+1,z,l,left+LIM,out);
  distribute(d,j+1,z+(1<<j),l,right+LIM,out);
}

static void setup(void){
  words=1<<m;N=bin(2*m,m)/2;
  for(int k=0;k<m;k++)for(int l=0;k+l<m;l++){
    int d=m-k-l,n=1<<d;
    Count *a=paths[k][l]=safe(n,sizeof(Count));
    Count init[3*LIM+4]={0};
    for(int h=0;h<=2*k;h++) init[LIM+h]=bin(2*k,h);
    distribute(d,0,0,l,init+LIM,a);
    Count check=0;
    for(int z=0;z<n;z++){ENSURE(a[z]>0);check+=a[z];}
    ENSURE(check==bin(2*m,m-k+l));
    for(int s=1;s<=m;s++){
      Count b=0;
      for(int i=0;i<2*s;i++) if(i+k>=s)
        b+=bin(2*s-1,i)*bin(2*m-2*s+1,m-k+l-i);
      block[k][l][s]=b;
      if(s<=k||s>m-l){ENSURE(b==check);}
      else {
        Count zc=0;
        for(int z=0;z<n;z++) if((z>>(s-k-1))&1) zc+=a[z];
        ENSURE(b==zc);
      }
    }
  }
  for(int z=0;z<words;z++) ENSURE(paths[0][0][z]==paths[0][0][words-1-z]);
}
static void clear_paths(void){
  for(int k=0;k<m;k++)for(int l=0;k+l<m;l++){free(paths[k][l]);paths[k][l]=0;}
}
static Proj get(int k,int l){
  Proj *D=&proj[k][l];
  if(D->all)return *D;
  int n=1<<(m-k-l);
  D->all=safe(n,sizeof(Count));D->both=safe(n,sizeof(Count));D->fix=safe(n,sizeof(Flag));
  if(k+l==0){
    int P=(1<<p)-1,Q=words-(1<<(q-1)),U=(1<<q)-1,V=words-(1<<(p-1));
    for(int x=0;x<n;x++){
      int on=((x&U)==U||(x&V)==V),off=!(x&P)||!(x&Q);
      ENSURE(!(on&&off));
      D->fix[x]=(Flag)(on-off);
      D->all[x]=off?0:paths[0][0][x];
    }
    for(int x=0;x<n;x++){
      if(D->fix[x]>0)ENSURE(D->fix[n-1-x]<0);
      D->both[x]=D->fix[n-1-x]<0?0:D->all[x];
    }
  } else {
    Proj E=k?get(k-1,l):get(k,l-1);
    for(int x=0;x<n;x++){
      int u=k?x*2:x,v=u+(k?1:n);
      D->fix[x]=E.fix[v];
      D->all[x]=E.all[u]+E.all[v];D->both[x]=E.both[u]+E.both[v];
    }
  }
  return *D;
}
static void clear_pair(void){
  for(int k=0;k<m;k++)for(int l=0;k+l<m;l++){
    Proj *D=&proj[k][l];free(D->all);free(D->both);free(D->fix);*D=(Proj){0,0,0};
  }
}

/* There are two oriented copies of the Boolean lattice. The vertex
   x in the upper copy stands for 1-f(complement x). Every interior
   edge points from a word to the same word with one more bit, even
   between the two copies. The residual table stores one flow per edge. */
static int dim,n,nvert,sinkdist;
static Flag *fixed;
typedef long long Flow;
static Int *coef,*cross,target;
static Flow *balance,*flow,goal;
static int unit;
static inline Flow scaled(Int a){
  ENSURE(a>=0);
  return (Flow)min2(goal,a>>unit);
}
static inline Flow smaller(Flow a,Flow b){return a<b?a:b;}
static int *level,*queue;
static unsigned char *ptr;
static inline int live(int x){return !fixed[x<n ? x : 2*n-1-x];}
static inline size_t slot(int x,int i){
  int bit=1<<i;
  unsigned z=(unsigned)(x&(bit-1)) + ((unsigned)x>>(i+1))*bit;
  return (size_t)i*n+z;
}
static inline Flow supply(int x){
  if(!live(x))return 0;
  Int a=x<n?-coef[x]:coef[2*n-1-x];
  return a<0?-scaled(-a):scaled(a);
}
static inline Flow limit(int x,int i){
  return (i==dim && cross)?scaled(cross[x&(n-1)]):goal;
}
static inline Flow room(int x,int i){
  Flow f=flow[slot(x,i)];
  return (x&(1<<i))?f:limit(x,i)-f;
}
static int bfs(void){
  int cnt=0;
  sinkdist=nvert;
  for(int x=0;x<nvert;x++){
    ptr[x]=0;
    if(balance[x]>0){level[x]=0;queue[cnt++]=x;}
    else level[x]=-1;
  }
  int roots=cnt;
  for(int j=0;j<cnt;j++){
    int x=queue[j],next=level[x]+1;
    if(next>sinkdist)break;
    for(int i=dim;i>=0;i--){
      int y=x^(1<<i);
      if(level[y]>=0||!live(y)||!room(x,i))continue;
      level[y]=next;queue[cnt++]=y;
      if(balance[y]<0)sinkdist=next;
    }
  }
  return sinkdist<nvert?roots:0;
}
static Flow push(int x,Flow amount){
  if(level[x]==sinkdist){
    if(balance[x]>=0)return 0;
    Flow used=smaller(amount,-balance[x]);balance[x]+=used;return used;
  }
  Flow used=0;
  for(;ptr[x]<=dim;ptr[x]++){
    int i=dim-ptr[x],bit=1<<i,y=x^bit;
    if(level[y]!=level[x]+1)continue;
    Flow cap=room(x,i);
    if(!cap)continue;
    Flow sent=push(y,smaller(cap,amount-used));
    flow[slot(x,i)]+=(x&bit)?-sent:sent;
    used+=sent;
    if(used==amount)break;
  }
  return used;
}
/* An independent pass checks all arcs and the balance at each vertex.
   It indexes stored edges by the two endpoints, obtained by inserting
   a zero at coordinate i of u. No residual search state is used. */
static void validate(void){
  for(int x=0;x<2*n;x++)balance[x]=0;
  for(int i=0;i<=dim;i++){
    int bit=1<<i;
    for(int u=0;u<n;u++){
      Flow f=flow[(size_t)i*n+u];
      if(!f)continue;
      int x=2*(u&~(bit-1))+(u&(bit-1)),y=x+bit;
      ENSURE(x>=0&&y<2*n&&live(x)&&live(y));
      ENSURE(f>0&&f<=goal);
      if(i==dim&&cross)ENSURE(((Int)f<<unit)<=cross[x]);
      balance[x]+=f;balance[y]-=f;
    }
  }
  Int first=0,last=0;
  for(int x=0;x<2*n;x++){
    Int a=(x<n?-coef[x]:coef[2*n-1-x]),b=(Int)balance[x]*((Int)1<<unit);
    if(!live(x)){ENSURE(!b);continue;}
    if(a>0){ENSURE(b>=0&&b<=a);first+=b;}
    else {ENSURE(b<=0&&b>=a);last-=b;}
  }
  ENSURE(first==last&&first==((Int)goal<<unit)&&first>=target);
}
static int flow_certificate(void){
  attempt++;
  nvert=2*n;
  unit=0;
  Int top=target;
  while(top>((Int)1<<57)){top=(top+1)/2;unit++;}
  goal=(Flow)top;
  ENSURE(goal>0&&unit<100);
  balance=safe(nvert,sizeof(Flow));
  queue=safe(nvert,sizeof(int));level=safe(nvert,sizeof(int));
  ptr=safe(nvert,sizeof(unsigned char));
  flow=safe((size_t)n*(dim+1),sizeof(Flow));
  for(int x=0;x<nvert;x++)balance[x]=supply(x);
  Flow need=goal;
  while(need){
    int roots=bfs();
    if(!roots)break;
    rounds++;
    if(sinkdist>max_layer)max_layer=sinkdist;
    Flow old=need;
    for(int j=0;j<roots&&need;j++){
      int x=queue[j];
      Flow f=push(x,smaller(need,balance[x]));
      balance[x]-=f;need-=f;
    }
    ENSURE(old>need);
  }
  if(!need){validate();certified++;}
  free(flow);free(balance);free(level);free(ptr);free(queue);
  return !need;
}
/* Objective: constant plus sum of coef[z] f(z), plus one
   cross[z] f(z) f(bar z) for each unordered pair, or exclusion of
   the pair when cross is null. Coefficients may be modified here. */
static int prove(int d,Flag *st,Int *price,Int *penalty){
  dim=d;n=1<<d;
  fixed=st;coef=price;cross=penalty;
  Int constant=0,independent=0,floor=0;
  for(int z=0;z<n/2;z++){
    int y=n-1-z;
    ENSURE(!penalty||(penalty[z]==penalty[y]&&penalty[z]>=0));
    if(st[z]>0){
      constant+=price[z];
      if(st[y]>0){ENSURE(penalty);constant+=penalty[z];}
      if(st[y]==0&&penalty)price[y]+=penalty[z];
    }
    if(st[y]>0){
      constant+=price[y];
      if(st[z]==0&&penalty)price[z]+=penalty[y];
    }
    Int c=st[z]?0:min2(0,price[z]), e=st[y]?0:min2(0,price[y]);
    floor+=c+e;
    if(!st[z]&&!st[y]){
      Int pick=min2(c,e);
      if(penalty)pick=min2(pick,price[z]+price[y]+penalty[z]);
      independent+=pick;
    }else independent+=c+e;
  }
  if(constant+independent>=0){direct++;return 1;}
  target=-2*(constant+floor);
  ENSURE(target>0);
  return flow_certificate();
}
static int single(int s,Row v){
  int k=v.a,l=v.b,d=m-k-l,len=1<<d;
  Count B=block[k][l][s];
  Proj z=get(k,l);
  Int *cost=safe(len,sizeof(Int)),*pen=safe(len,sizeof(Int));
  for(int i=0;i<len;i++){
    cost[i]=(Int)N*paths[k][l][i]-(Int)B*z.all[i];
    pen[i]=(Int)B*z.both[i];
  }
  int ok=prove(d,z.fix,cost,pen);
  free(cost);free(pen);
  return ok;
}
static int joint(int s,Row v,int t,Row w,int a,int b){
  combined++;
  Count B=a*block[v.a][v.b][s]+b*block[w.a][w.b][t];
  Int *price=safe(words,sizeof(Int));
  for(int z=0;z<words;z++)price[z]=-(Int)B*paths[0][0][z];
  for(int j=0;j<2;j++){
    int k=(j?w:v).a,l=(j?w:v).b;
    int mask=((1<<k)-1)|(words-(1<<(m-l)));
    for(int z=0;z<(1<<(m-k-l));z++)
      price[mask|(z<<k)]+=(Int)(j?b:a)*N*paths[k][l][z];
  }
  int ok=prove(m,get(0,0).fix,price,0);
  free(price);return ok;
}
/* Search for at most two indices, one of which always works on all
   rows for the current pair of pivot marks. Failure of this particular
   proof search never implies a counterexample. */
static Row bad[LIM+1][ROWS];
static int misses[LIM+1],order[LIM+1],paired;
static int paircheck(int s,int t){
  /* Only combine opposite pure rows for two adjacent marks.
     This is a search heuristic. A failed search is inconclusive. */
  if(absI(t-s)!=1)return 0;
  for(int i=0;i<misses[s];i++)if(s<t?bad[s][i].b:bad[s][i].a)return 0;
  for(int j=0;j<misses[t];j++)if(s<t?bad[t][j].a:bad[t][j].b)return 0;
  for(int i=0;i<misses[s];i++)for(int j=0;j<misses[t];j++){
    Row v=bad[s][i],w=bad[t][j];
    const int mul[][2]={{1,1},{1,2},{2,1},{3,2},{2,3},{3,1},{1,3},{4,3},{3,4}};
    int covered=0;
    for(unsigned u=0;u<sizeof(mul)/sizeof(mul[0]);u++){
      int a=mul[u][0],b=mul[u][1];
      if(joint(s,v,t,w,a,b)){
        printf("  row %d (%d,%d) + %d (%d,%d) multipliers %d %d\n",s,v.a,v.b,t,w.a,w.b,a,b);
        covered=1;break;
      }
    }
    if(!covered)return 0;
  }
  return 1;
}
static int key(int s){return absI((p+m+1-q)*s-m*p);}
static int examine(void){
  int len=0;
  Count pass[LIM+1][LIM+1]={0},defer[LIM+1][LIM+1]={0};
  for(int s=p;s<=q;s++){
    int i=len++;while(i>0&&key(s)<key(order[i-1])){order[i]=order[i-1];i--;}
    order[i]=s;
  }
  for(int i=0;i<len;i++){
    int s=order[i];
    misses[s]=0;
    for(int sum=1;sum<m;sum++)for(int k=0;k<=sum;k++){
      int l=sum-k;
      if(k>=q||l>=m-p+1)continue;
      Row v={k,l};
      /* Success at a larger block count proves this row directly.
         A deferred harder row must still be covered by a joint proof. */
      Count B=block[k][l][s];
      if(pass[k][l]>=B)continue;
      if((!defer[k][l]||B<defer[k][l])&&single(s,v))pass[k][l]=B;
      else {if(!defer[k][l]||B<defer[k][l])defer[k][l]=B;bad[s][misses[s]++]=v;}
    }
    if(!misses[s]){printf(" single=%d",s);return 1;}
    printf(" try=%d(%d)",s,misses[s]);fflush(0);
    for(int j=0;j<i;j++){
      int t=order[j];
      if(paircheck(t,s)){printf(" choices=%d,%d",t,s);paired++;return 1;}
    }
  }
  printf(" NO CERTIFICATE p=%d q=%d\n",p,q);
  for(int i=0;i<len;i++){
    int s=order[i];printf(" index=%d:",s);
    for(int j=0;j<misses[s];j++)printf(" %d,%d",bad[s][j].a,bad[s][j].b);
    printf("\n");
  }
  return 0;
}
int main(int argc,char **argv){
  ENSURE(argc==3||argc==5);
  int first=atoi(argv[1]),last=atoi(argv[2]);
  ENSURE(first>0&&last>=first&&last<=LIM);
  for(int i=0;i<LEN;i++){
    C[i][0]=C[i][i]=1;
    for(int j=1;j<i;j++)C[i][j]=C[i-1][j-1]+C[i-1][j];
  }
  int fail=0;
  for(m=first;m<=last;m++){
    double start=now();
    direct=attempt=certified=combined=rounds=0;paired=max_layer=0;
    int total=0,miss=0;
    setup();
    for(p=2;p<=(m+1)/2;p++)for(q=p+1;p+q<=m+1;q++){
      if(argc==5&&(p!=atoi(argv[3])||q!=atoi(argv[4])))continue;
      printf("m=%d p=%d q=%d",m,p,q);fflush(0);
      total++;
      int ok=examine();miss+=!ok;
      clear_pair();
      printf("  t=%.2f\n",now()-start);fflush(0);
    }
    if(argc==5)ENSURE(total==1);
    else ENSURE(total==(m<3?0:(m-2)*(m-2)/4));
    clear_paths();
    printf("%s m=%d pivot_pairs=%d uncertified=%d paired=%d direct=%ld attempts=%ld verified_flows=%ld joint_attempts=%ld phases=%ld max_distance=%d seconds=%.2f\n",
      miss?"INCOMPLETE":argc==5?"LOCAL":"PASS",m,total,miss,paired,direct,attempt,certified,combined,rounds,max_layer,now()-start);
    fflush(0);fail+=miss;
  }
  return fail!=0;
}
