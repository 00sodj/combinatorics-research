// audit_three_alt.cpp: additional three-entry box check.
// Reuse the dyadic primitives of audit_regrid.cpp. Differentiate the
// contact equations automatically, without the Python n=3 Jacobian.
// Compile and run with a C++20 compiler supporting signed __int128.
#if __has_include(<stdio.h>) && __has_include(<stdlib.h>)
#include <stdio.h>
#include <stdlib.h>
#else
// For standalone Clang installations with a C runtime but no C headers.
extern "C" int printf(const char*, ...);
extern "C" void exit(int);
extern "C" int atoi(const char*);
#endif
using ll=long long;
using wide=__int128;
constexpr int bits=26;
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
    // Used only for exact 1/2 and for proposed preconditioner entries.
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
inline ll isqrt(ll x){
    wide t=(wide)x*S;
    ll k=0;
    for(ll v=1ll<<52;v;v>>=1)if((wide)(k+v)*(k+v)<=t)k+=v;
    return k;
}
inline I root(I x){
    if(x.a<=0){bad=true;return I();}
    return I(isqrt(x.a),isqrt(x.b)+1);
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


int mode=0;
I ZR;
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



inline D radical(const D& x){
    D y(root(x.v));
    for(int i=0;i<5;i++)y.r[i]=x.r[i]/(2*y.v);
    return y;
}
inline I radical(I x){return root(x);}

template<class X,bool early=true> bool system3(const Box& b, Eval& e){
    X L=var(X(),b,0),z=var(X(),b,1),t=var(X(),b,2),p=var(X(),b,4);
    X d,u;
    if(mode<2){
        u=p;
        d=radical((1-u)*(1-u)-4*z*u*u);
    }else{
        d=p;
        X a=1-d*d;
        u=a/(1+radical(1+(4*z-1)*a));
    }
    X T=(1-u+d)/2,V=(1-u-d)/2,R=1+u;
    X y[3]={0,t,1},w[3]={1,jexp(-R*L*t),jexp(-R*L)};
    X W=w[0]+w[1]+w[2];
    for(int i=0;i<3;i++){
        int j=(i+1)%3,k=(i+2)%3;
        X a=y[i]-y[j],h=y[i]-y[k];
        X H=(w[j]*prod(u*L,-a)+w[k]*prod(u*L,-h))/W;
        X Dn=prod(V*L,a)+prod(T*L,h);
        fill(e,i,H*(2+R*L*H)+z*Dn);
        if(early && e.f[i].nonzero())return true;
    }
    // Dummy fourth variable is fixed at zero, with its own equation.
    fill(e,3,var(X(),b,3));
    return false;
}
}
template<bool jac> bool calc(const Box& b,Eval& out){
    if(jac){
        I R=mode<2?1+b.x[4]:I(1);
        if((R*b.x[0]*b.x[1]).a>S)return true;
        Eval pre;
        if(End::system3<I>(b,pre))return true;
        return End::system3<End::D>(b,out);
    }
    // A midpoint requires all entries even when some are nonzero.
    return End::system3<I,false>(b,out);
}

long long tested=0,regular=0,retry=0,oversize=0;
int depthmax=0;
// Return -1 on exclusion, 1 for a regular box and 0 if another pass or
// a split is needed. The caller ignores *all* changes when bad is set.
int trim(Box& b){
    Eval e,f;
    bool excluded=calc<true>(b,e);
    if(bad)return 0;
    if(excluded)return -1;
    Box c;
    ll rad[5];
    for(int j=0;j<5;j++){c.x[j]=b.x[j].mid();rad[j]=b.x[j].rad();}
    calc<false>(c,f);
    for(int i=0;i<4;i++){
        I v=f.f[i];
        for(int j=0;j<5;j++)v=v+e.J[i][j]*I(-rad[j],rad[j]);
        if(v.nonzero())return -1;
    }
    double trial[4][4];
    if(!inverse(e,trial))return 0;
    I K[4][4];
    for(int i=0;i<4;i++)for(int j=0;j<4;j++)K[i][j]=I(trial[i][j]);
    ll bound=0;
    bool good=true;
    for(int i=0;i<4;i++){
        I w=c.x[i];
        for(int j=0;j<4;j++)w=w-I(K[i][j])*f.f[j];
        ll norm=0;
        for(int j=0;j<5;j++){
            I a=ident(i,j);
            for(int k=0;k<4;k++)a=a-I(K[i][k])*e.J[k][j];
            if(j<4)norm=mn(S,norm+a.mag());
            w=w+a*I(-rad[j],rad[j]);
        }
        if(bad)return 0;
        bound=mx(bound,norm);
        if(norm>=S)good=false;
        b.x[i].a=mx(b.x[i].a,w.a);b.x[i].b=mn(b.x[i].b,w.b);
        if(b.x[i].a>b.x[i].b)return -1;
    }
    if(good && b.x[0].a>0 && b.x[0].b<12*S && b.x[1].a>ZR.a && b.x[1].b<ZR.b)
        return 1;
    return 0;
}
inline void dump(const Box& b,int depth){
    printf("%lld / %lld | %lld %lld | %d %d | ",tested,regular,retry,oversize,depth,depthmax);
    for(I x:b.x)printf("[%.9g,%.9g] ",(double)x.a/S,(double)x.b/S);
    printf("\n");
}
inline double scale(int i){return i==0?2:i==1?4:i==2?3:i==3?0:2;}
inline double size(const Box& b){
    double s=0;for(int i=0;i<4;i++)s+=b.x[i].rad()*scale(i);
    return s;
}
void search(Box b,int depth){
    tested++;
    if(depth>depthmax)depthmax=depth;
    if(depth>79)dump(b,depth);
    check(depth<80,"depth");
    double init=size(b);
    Box orig=b;
    bad=false;
    int status=trim(b);
    if(bad){bad=false;status=0;b=orig;oversize++;}
    if(status<0)return;
    if(status>0){regular++;return;}
    if(size(b)<.7*init){retry++;search(b,depth+1);return;}
    int k=0;
    for(int i=1;i<5;i++)if(b.x[i].rad()*scale(i)>b.x[k].rad()*scale(k))k=i;
    ll m=b.x[k].mid();
    check(b.x[k].a<m&&m<b.x[k].b,"split");
    Box c=b;
    c.x[k].b=m;b.x[k].a=m;
    search(c,depth+1);search(b,depth+1);
}


int main(){
    init();
    for(mode=0;mode<=2;mode++){
        tested=regular=retry=oversize=0;depthmax=0;
        ZR=I(70,78)/I(100);
        int a=mode==0?-100:0, b=mode==0?0:mode==1?28:56;
        for(int p=a;p<b;p++){
            Box X{{I(0,12),ZR,I(0,1),I(0),I(p,p+1)/I(100)}};
            check(!bad,"initial box");
            search(X,0);
        }
        printf("mode %d: %lld boxes, %lld regular, %lld retries, %lld overflow splits, depth %d\n",
            mode,tested,regular,retry,oversize,depthmax);
    }
    printf("all three charts passed\n");
}
