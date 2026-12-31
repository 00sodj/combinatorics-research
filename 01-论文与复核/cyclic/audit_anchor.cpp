// audit_anchor.cpp. Independent automatic differentiation and fresh
// interval subdivision for the u=0 anchor used by both supplements.
// Dyadic primitives are shared with audit_regrid.cpp, here at step 2^-43.
// The six-place coordinates from Section 8 propose the small boxes.
// Their existence and uniqueness are proved by a strict contraction test.
// Compile with a C++20 compiler supporting signed __int128.
#if __has_include(<stdio.h>) && __has_include(<stdlib.h>)
#include <stdio.h>
#include <stdlib.h>
#else
// For standalone Clang installations with a C runtime but no C headers.
extern "C" int printf(const char*, ...);
extern "C" void exit(int);
#endif
using ll=long long;
using wide=__int128;
constexpr int bits=43;
constexpr ll S=1ll<<bits, M=1ll<<61;
static_assert(sizeof(ll)==8 && sizeof(wide)==16 && (-3ll>>1)==-2);
static bool bad=false;
static inline void check(bool ok,const char* msg="check"){
    if(!ok){printf("FAILED: %s\n",msg);exit(1);}
}
inline double ab(double t){return __builtin_fabs(t);}
inline ll absint(ll x){return x>=0?x:-x;}
template<class T> inline T mn(T a,T b){return a<b?a:b;}
template<class T> inline T mx(T a,T b){return a>b?a:b;}
inline wide floor_div(wide x,ll y){return x/y-((x<0)&&(x%y!=0));}
inline wide ceil_div(wide x,ll y){return -floor_div(-x,y);}
struct I {
    ll a,b;
    I():a(0),b(0){}
    I(int x):a(x*S),b(x*S){}
    I(int x,int y):a(x*S),b(y*S){}
    I(ll x):a(x),b(x){}
    I(ll x,ll y):a(x),b(y){}
    // Used only for proposed preconditioner entries.
    I(double x){
        if(!(ab(x)<(double)(M/S))){bad=true;x=0;}
        a=b=(ll)(x*S);
    }
    ll mid()const{return (a+b)>>1;}
    ll rad()const{return b-mid();}
    ll mag()const{return mx(-a,b);}
    bool nonzero()const{return a>0 || b<0;}
};
inline I make(wide a,wide b){
    if(a < -M || b > M || a>b){bad=true;return I();}
    return I((ll)a,(ll)b);
}
inline I operator-(I x){return I(-x.b,-x.a);}
inline I operator+(I x,I y){return make(x.a+y.a,x.b+y.b);}
inline I operator-(I x,I y){return make(x.a-y.b,x.b-y.a);}
inline I operator*(I x,I y){
    wide a=(wide)x.a*y.a,b=(wide)x.a*y.b,c=(wide)x.b*y.a,d=(wide)x.b*y.b;
    return make(floor_div(mn(mn(a,b),mn(c,d)),S),ceil_div(mx(mx(a,b),mx(c,d)),S));
}
inline I operator/(I x,I y){
    if(y.a<=0||y.a>y.b){bad=true;return I();}
    return make(floor_div((wide)x.a*S,x.a>=0?y.b:y.a),
                ceil_div((wide)x.b*S,x.b>=0?y.a:y.b));
}
inline I sq(I x){
    wide a=(wide)x.a*x.a,b=(wide)x.b*x.b;
    return make(x.nonzero()?floor_div(mn(a,b),S):0,ceil_div(mx(a,b),S));
}
// Bounds for e^x and the two moments. Horner evaluation at a point
// v/(S*2^n) in [-1,1]. Each coefficient uses its floor and the next grid
// point. At degree 17 the analytic remainder is below one grid unit.
constexpr int terms=17;
ll coef[3][terms+1];
void init(){
    ll fact=1;
    for(int j=0;j<=terms;j++){
        if(j)fact*=j;
        coef[0][j]=S/fact;
        coef[1][j]=S/(fact*(j+1));
        coef[2][j]=S/(fact*(j+2));
    }
}
inline I series(ll v,int n,int index){
    ll a=0,b=0;
    for(int j=terms;j>=0;j--){
        ll l=v>=0?a:b,h=v>=0?b:a,t=coef[index][j];
        a=t+(ll)floor_div((wide)v*l,S<<n);
        b=t+1+(ll)ceil_div((wide)v*h,S<<n);
    }
    return I(a-1,b+1);
}
inline I expt(ll v){
    if(absint(v)>64*S){bad=true;return I();}
    int n=0;
    while(absint(v)>(S<<n))++n;
    I x=series(v,n,0);
    for(int i=0;i<n;i++)x=sq(x);
    return x;
}
inline I expi(I v){return I(expt(v.a).a,expt(v.b).b);}
struct ED{ I e,g; };
inline ED mpt(ll v){
    if(absint(v)>S){
        I r=expt(v);
        return {(v>0?r-1:1-r)/I(absint(v)),((I(v)-1)*r+1)/sq(I(v))};
    }
    return {series(v,0,1),series(v,0,2)};
}
inline ED moment(I v){
    ED l=mpt(v.a),h=mpt(v.b);
    return {I(l.e.a,h.e.b),I(l.g.a,h.g.b)};
}
inline I ident(int i,int j){return I(i==j?1:0);}
struct Box{I x[5];};
struct Eval{I f[4],J[4][5];};
inline bool inverse(const Eval& e, double K[4][4]){
    double a[4][8];
    for(int i=0;i<4;i++)for(int j=0;j<4;j++){
        a[i][j]=(double)e.J[i][j].mid()/S;a[i][j+4]=(i==j);
    }
    for(int j=0;j<4;j++){
        int m=j;
        for(int i=j+1;i<4;i++)if(ab(a[i][j])>ab(a[m][j]))m=i;
        if(ab(a[m][j])<1.e-13)return false;
        if(m!=j)for(int k=j;k<8;k++){
            double tmp=a[m][k];a[m][k]=a[j][k];a[j][k]=tmp;
        }
        double t=a[j][j];
        for(int k=j;k<8;k++)a[j][k]/=t;
        for(int i=0;i<4;i++)if(i!=j){
            t=a[i][j];
            for(int k=j;k<8;k++)a[i][k]-=t*a[j][k];
        }
    }
    for(int i=0;i<4;i++)for(int j=0;j<4;j++){
        K[i][j]=a[i][j+4];
        if(!(ab(K[i][j])<1.e6))return false;
    }
    return true;
}


namespace End {
// D carries a value and its five partial derivatives.
struct D {
    I v,r[5];
    D()=default;
    D(int t):v(t){}
    D(I t):v(t){}
    D(I t,int i):v(t){r[i]=1;}
};
inline D operator+(const D&x,const D&y){
    D z;z.v=x.v+y.v;
    for(int i=0;i<5;i++)z.r[i]=x.r[i]+y.r[i];
    return z;
}
inline D operator-(const D&x){
    D z;z.v=-x.v;
    for(int i=0;i<5;i++)z.r[i]=-x.r[i];
    return z;
}
inline D operator-(const D&x,const D&y){
    D z;z.v=x.v-y.v;
    for(int i=0;i<5;i++)z.r[i]=x.r[i]-y.r[i];
    return z;
}
inline D operator*(const D&x,const D&y){
    D z;z.v=x.v*y.v;
    for(int i=0;i<5;i++)z.r[i]=x.r[i]*y.v+x.v*y.r[i];
    return z;
}
inline D operator/(const D&x,const D&y){
    D z;z.v=x.v/y.v;
    for(int i=0;i<5;i++)z.r[i]=(x.r[i]-z.v*y.r[i])/y.v;
    return z;
}
inline D jexp(const D&x){
    D z;z.v=expi(x.v);
    for(int i=0;i<5;i++)z.r[i]=x.r[i]*z.v;
    return z;
}
inline D prod(const D& a,const D&x){
    D z;
    I t=a.v*x.v;
    ED m=moment(t);
    I v=expi(t),w=sq(x.v)*m.g;
    z.v=x.v*m.e;
    for(int i=0;i<5;i++)z.r[i]=v*x.r[i]+w*a.r[i];
    return z;
}
inline I jexp(I x){return expi(x);}
inline I prod(I a,I x){return x*moment(a*x).e;}
inline void fill(Eval& e,int i,const D& x){
    e.f[i]=x.v;
    for(int j=0;j<5;j++)e.J[i][j]=x.r[j];
}
inline void fill(Eval& e,int i,I x){e.f[i]=x;}
inline D var(D,const Box& b,int j){return D(b.x[j],j);}
inline I var(I,const Box& b,int j){return b.x[j];}

int n,m;

template<class X>
void anchor_system(const Box& b, Eval& e){
    X L=var(X(),b,0),g=var(X(),b,1);
    X y[4],w[4],total=0;
    y[0]=0;
    int index=2;
    for(int i=1;i<n;i++) y[i]=i==m ? X(1) : var(X(),b,index++);
    for(int j=0;j<n;j++){
        w[j]=jexp(-L*y[j]);
        total=total+w[j];
    }
    for(int i=0;i<n;i++){
        X h=0;
        for(int j=0;j<n;j++)if(i!=j)h=h+w[j]*(y[j]-y[i]);
        h=h/total;
        X diff=y[i]-y[(i+1)%n]+prod(L,y[i]-y[(i+n-1)%n]);
        fill(e,i,h*(2+L*h)+g*diff);
    }
    if(n==3)fill(e,3,var(X(),b,3));
}
}

using End::n;
using End::m;
Box target;
ll tried, entered, splits;
// For each fixed b and K, a root in b lies in the image of
// x -> x-K f(x). Bound this image by integrating its derivative from
// the midpoint. In test mode, prove strict inclusion *and* contraction.
enum answer{none,unknown,one};
answer decide(const Box& b,bool test){
    Box c;
    I steps[4];
    for(int j=0;j<4;j++){
        c.x[j]=b.x[j].mid();
        steps[j]=b.x[j]-c.x[j];
    }
    Eval e,f;
    End::anchor_system<End::D>(b,e);
    End::anchor_system<I>(c,f);
    if(bad)return unknown;
    for(int i=0;i<4;i++){
        I residual=f.f[i];
        for(int j=0;j<4;j++)residual=residual+e.J[i][j]*steps[j];
        if(e.f[i].nonzero()||residual.nonzero())return none;
    }
    double guess[4][4];
    if(!inverse(e,guess))return unknown;
    for(int i=0;i<4;i++){
        I t=c.x[i], mag=0;
        for(int k=0;k<4;k++)t=t-I(guess[i][k])*f.f[k];
        for(int j=0;j<4;j++){
            I deriv=ident(i,j);
            for(int k=0;k<4;k++)deriv=deriv-I(guess[i][k])*e.J[k][j];
            mag=mag+I(deriv.mag());
            t=t+deriv*steps[j];
        }
        if(bad)return unknown;
        if(t.b<b.x[i].a||t.a>b.x[i].b)return none;
        if(test&&(mag.b>=S||t.a<=b.x[i].a||t.b>=b.x[i].b))return unknown;
    }
    return test ? one : unknown;
}

bool covered(const Box& b){
    if(m!=2)return false;
    for(int i=0;i<4;i++){
        if(target.x[i].a>b.x[i].a||target.x[i].b<b.x[i].b)return false;
    }
    return true;
}

void exhaust(const Box& b,int depth){
    check(depth<150,"depth");
    tried++;
    if(covered(b)){entered++;return;}
    bad=false;
    answer result=decide(b,false);
    if(!bad&&result==none)return;
    if(bad){bad=false;splits++;}
    int k=0;
    ll best=0;
    for(int j=0;j<n;j++){
        ll sz=(b.x[j].b-b.x[j].a)*(j==0?2:j==1?6:5);
        if(sz>best){best=sz;k=j;}
    }
    ll mid=b.x[k].mid();
    check(b.x[k].a<mid&&mid<b.x[k].b,"split");
    Box a=b,c=b;
    a.x[k].b=mid;
    c.x[k].a=mid;
    exhaust(a,depth+1);
    exhaust(c,depth+1);
}

int main(){
    init();
    int seeds[2][4]={{688193,708297,773217,0},
                     {604692,1002881,455074,751914}};
    for(n=3;n<=4;n++){
        m=2;
        I delta(-S/65536,S/65536);
        for(int j=0;j<4;j++){
            // The rounded seed is only a proposal.
            wide scaled=(wide)seeds[n-3][j]*S;
            target.x[j]=make(floor_div(scaled,1000000),ceil_div(scaled,1000000))+delta;
        }
        check(!bad&&decide(target,true)==one&&!bad,"isolating neighborhood");
        check(target.x[0].a>0&&target.x[0].b<S,"spread");
        check(target.x[1].a>(n==3?I(7)/I(10):I(501)/I(500)).b,"lower bound");
        check(target.x[1].b<(n==3?I(78)/I(100):I(1009)/I(1000)).a,"upper bound");
        check(target.x[2].a>0&&target.x[2].b<S,"shape");
        if(n==4)check(target.x[2].b<target.x[3].a&&target.x[3].b<S,"order");
        for(m=1;m<n;m++){
            I range=n==3 ? I(7,80)/I(10):I(501,8000)/I(500);
            Box b{{I(0,34)/I(10),range,I(0,1),n==3?I(0):I(0,1),I(0)}};
            check(!bad,"initial domain");
            tried=entered=splits=0;
            exhaust(b,0);
            check((m==2)==(entered>0),"root coverage");
            printf("n=%d, m=%d: %lld boxes, %lld inside unique root neighborhood, %lld range retries\n",
                   n,m+1,tried,entered,splits);
        }
    }
    printf("Both anchor classifications passed.\n");
    return 0;
}
