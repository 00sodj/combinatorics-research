// verify_four.cpp. Exhaustive certificate for four-analytic.tex.
// Compile with a C++20 compiler supporting signed __int128, e.g.
// g++ -std=c++20 -O3 -ffp-contract=off verify_four.cpp -o verify_four
// Run ./verify_four for all tests. No external data or libraries required.

// Dyadic interval arithmetic. Every accepted inequality is checked by
// integer operations. Floating point is used only to propose preconditioners,
// subdivision priorities and initial guesses for the integer square root.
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
constexpr int bits=41;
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
inline wide floor_div(wide x,ll y){return x>=0?x/y:-((-x+y-1)/y);}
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
    return make(mn(mn(a,b),mn(c,d))>>bits,-((-mx(mx(a,b),mx(c,d)))>>bits));
}
inline I operator/(I x,I y){
    if(y.a<=0){bad=true;return I();}
    return make(floor_div((wide)x.a*S,x.a>=0?y.b:y.a),
                ceil_div((wide)x.b*S,x.b>=0?y.a:y.b));
}
inline I sq(I x){
    wide a=(wide)x.a*x.a,b=(wide)x.b*x.b;
    return make(x.nonzero()?mn(a,b)>>bits:0,-((-mx(a,b))>>bits));
}
inline ll isqrt(ll x){
    wide t=(wide)x*S;
    double q=__builtin_sqrt((double)t);
    check(q>=0 && q<1.e18,"square-root seed");
    ll k=(ll)q;
    while((wide)k*k>t) --k;
    while((wide)(k+1)*(k+1)<=t) ++k;
    return k;
}
inline I root(I x){
    if(x.a<=0){bad=true;return I();}
    return I(isqrt(x.a),isqrt(x.b)+1);
}
// Bounds for e^x and the two moments. Horner evaluation at a point
// v/(S*2^n) in [-1,1]. Each coefficient uses its floor and the next grid
// point. The analytic remainder is below one grid unit.
constexpr int terms=16;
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
        a=t+(ll)(((wide)v*l)>>(bits+n));
        b=t+1-(ll)((-(wide)v*h)>>(bits+n));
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


int mode=0, pos=2;
I ZR;
template<bool jac>
bool normal(const Box& b, Eval& out){
    // Modes 0 and 2 in Section 3. Columns correspond to L,z,t,v,xi.
    // A true result means an exclusion, subject to the global bad flag.
    I L=b.x[0], z=b.x[1], p=b.x[4], u,d,T,V;
    I dy0=0,dy1=0,dt0,dv0,dt1,dv1;
    if(mode<2){
        u=p;
        I w=1-2*u+(1-4*z)*sq(u);
        if(w.a<S/100){bad=true;return false;}
        d=root(w);
        T=.5*(1-u+d);
        V=z*sq(u)/T;
        if(jac) {
            I dd=(u-1-4*z*u)/d;
            dy1=1;
            dt0=-sq(u)/d;dv0=-dt0;
            dt1=(dd-1)*.5;dv1=(-1-dd)*.5;
        }
    }else{
        d=p;
        I w=1-sq(d),r=root(1+(4*z-1)*w);
        u=w/(1+r);
        T=(1-u+d)*.5;V=(1-u-d)*.5;
        if(jac) {
            dy0=-2*sq(u)/r;dy1=-d/r;
            dt0=dv0=-dy0*.5;
            dt1=(1-dy1)*.5;dv1=(-1-dy1)*.5;
        }
    }
    I R=1+u;
    int j0=pos==1?2:1,j1=pos==3?2:3;
    I y[4];y[pos]=1;y[j0]=b.x[2];y[j1]=b.x[3];
    if(jac) {
        if((R*L*z).a>S*(pos==2?2:1))return true;
        if((R*L*z*(2-y[(pos+1)%4]-y[(pos+3)%4])).a>S)return true;
        if(u.b<0 && (R*expi(-u*L)-4*(1-u)).a>0)return true;
    }
    I w[4]={1,expi(-R*L*y[1]),expi(-R*L*y[2]),expi(-R*L*y[3])};
    I sum=w[0]+w[1]+w[2]+w[3];
    I rho[4],mu=0;
    for(int i=0;i<4;i++) {rho[i]=w[i]/sum;mu=mu+y[i]*rho[i];}
    int ord[4]={pos,0,j0,j1};
    for(int idx=0;idx<4;idx++) {
        int i=ord[idx],a=(i+1)%4,c=(i+3)%4;
        I x=y[i]-y[a],h=y[i]-y[c],v=V*L*x,t=T*L*h;
        ED e1=moment(v),e2=moment(t);
        I D=x*e1.e+h*e2.e;
        I H=0,H0[4],Q[4],M=0,N=0;
        for(int j=0;j<4;j++)if(i!=j){
            I k=y[j]-y[i],arg=u*L*k;
            ED e=moment(arg);
            H0[j]=k*e.e;
            H=H+rho[j]*H0[j];
            if(jac){
                M=M+rho[j]*H0[j]*(y[j]-mu);
                N=N+rho[j]*sq(k)*e.g;
                Q[j]=1+arg*e.e;
            }
        }
        out.f[i]=H*(2+R*L*H)+z*D;
        if(!jac)continue;
        if(out.f[i].nonzero())return true;
        I hl=-R*M+u*N, hu=L*(N-M);
        I U=sq(x)*e1.g,W=sq(h)*e2.g,C=2*(1+R*L*H);
        I du=C*hu+L*sq(H);
        I va=1+v*e1.e,ht=1+t*e2.e;
        out.J[i][0]=C*hl+R*sq(H)+z*(V*U+T*W);
        out.J[i][1]=D+dy0*du+z*L*(dv0*U+dt0*W);
        out.J[i][4]=dy1*du+z*L*(dv1*U+dt1*W);
        for(int k=2;k<=3;k++){
            int j=k==2?j0:j1;
            I hj=-R*L*rho[j]*(H0[j]-H);
            if(i!=j)hj=hj+rho[j]*Q[j];
            else for(int b=0;b<4;b++)if(b!=i)hj=hj-rho[b]*Q[b];
            int dx=(i==j)-(a==j),dh=(i==j)-(c==j);
            out.J[i][k]=C*hj+z*(dx*va+dh*ht);
        }
    }
    return false;
}

namespace End {
// Mode 3, with the R=0 singularity removed as in Section 4.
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


template<class X>
bool endcalc(const Box& b,Eval& out){
    int j0=pos==1?2:1,j1=pos==3?2:3;
    X L=var(X(),b,0),p=var(X(),b,4),alpha=var(X(),b,1)/p;
    X R=(p*p-1)/125,tau=(alpha-1)/2,sigma=-(alpha+1)/2;
    X T=1+R*tau,V=1+R*sigma;
    X y[4],a[4],w[4],A[4],K=0,U=0,W=0,Z=0;
    y[pos]=1;y[j0]=var(X(),b,2);y[j1]=var(X(),b,3);
    X v=-R*L;
    for(int i=0;i<4;i++) {
        a[i]=jexp(-L*y[i]);w[i]=jexp(v*y[i]);W=W+w[i];Z=Z+a[i];
        A[i]=prod(-L,y[i]);K=K+A[i];U=U-prod(v,y[i]);
    }
    X alt=(2*K-4*(A[1]+A[3]))/Z;
    X B[4],J[4];
    for(int j=0;j<4;j++)B[j]=(K-4*A[j])/Z;
    for(int i=0;i<4;i++){
        int j=(i+1)%4,k=(i+3)%4;
        X b1=-tau*y[i]-sigma*y[j],b2=-sigma*y[i]-tau*y[k];
        X q=0;
        for(int a=0;a<4;a++)if(a!=i)q=q+w[a]*prod(L,(1-R)*(y[i]-y[a]));
        X v1=a[j]*T*(U+W*prod(-v,b1)),v2=a[k]*V*(U+W*prod(-v,b2));
        J[i]=q/W+(v1+v2)/Z+tau*B[j]+sigma*B[k];
    }
    fill(out,0,alt+R*J[0]);fill(out,1,J[0]-J[2]);
    fill(out,2,J[1]-J[3]);fill(out,3,J[0]+J[1]+J[2]+J[3]);
    for(int i=0;i<4;i++)if(out.f[i].nonzero())return true;
    return false;
}

}

template<bool jac>
bool calc(const Box& b,Eval& out){
    if(mode!=3)return normal<jac>(b,out);
    if(jac)return End::endcalc<End::D>(b,out);
    return End::endcalc<I>(b,out);
}


// Check extra inequalities at potential roots. Only integer enclosures
// enter these checks. The trial inverse K need not have known accuracy.
bool tangent(const Eval& e,const I K[4][4],ll norm,int which,int sign){
    I c[4];
    for(int i=0;i<4;i++){
        I x;
        for(int j=0;j<4;j++)x=x-K[i][j]*I(e.J[j][4].mid());
        c[i]=I(x.mid());
    }
    I residual[4];
    for(int i=0;i<4;i++){
        I x=e.J[i][4];
        for(int j=0;j<4;j++)x=x+e.J[i][j]*c[j];
        residual[i]=x;
    }
    ll error=0;
    for(int i=0;i<4;i++){
        I x;
        for(int j=0;j<4;j++)x=x+K[i][j]*residual[j];
        error=mx(error,x.mag());
    }
    if(bad)return false;
    I v=sign*(which==4?c[3]-c[2]:c[which]);
    return (wide)v.a*(S-norm)>(wide)(which==4?2:1)*S*error;
}

bool extras(const Box& b,const Eval& e,const I K[4][4],ll norm){
    I p=b.x[4],w=b.x[1],t=b.x[2],v=b.x[3];
    if(pos==1)return false;
    if(mode==3){
        if(100*p.a<249*S || 100*p.b>259*S){
            I R=(sq(p)-1)/125;
            I z=1+R*(1-R*(3+sq(w/p))/4)/sq(1-R);
            if((wide)1000000*z.b >= (wide)1006977*S)return false;
        }
        int j=pos==2?3:2;
        if(b.x[j].b>=b.x[5-j].a || b.x[5-j].b>=S)return false;
        if(b.x[j].a>0)return true;
        return 100000*p.a>259368*S && 100000*p.b<259369*S &&
               tangent(e,K,norm,j,pos==2?-1:1);
    }
    if(mode==0 && p.a<=0 && p.b>=0 &&
       (wide)1000*w.a<=(wide)1002*S)return false;
    if((wide)100000*w.b>=(wide)100697*S || t.a<=0)return false;
    if(mode==2){
        if(pos!=2 || v.b>=S)return false;
        return t.b<v.a || (1000*p.b<S && tangent(e,K,norm,4,1));
    }
    if(t.b>=v.a)return false;
    if(v.b<S)return true;
    return 1000000*p.a > -600200*S && 1000000*p.b < -600198*S &&
           tangent(e,K,norm,3,pos==2?-1:1);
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
    // Interval Gauss--Jordan contraction on the mean-value system.
    I U[4][6];
    for(int i=0;i<4;i++){
        for(int j=0;j<5;j++)U[i][j]=e.J[i][j];
        U[i][5]=f.f[i];
    }
    bool used[5]={false,false,false,false,true};
    for(int k=0;k<4;k++){
        int a=-1,j=-1;
        double best=0;
        for(int m=k;m<4;m++)for(int s=0;s<4;s++)if(!used[s]){
            double v=mn(ab(U[m][s].a),ab(U[m][s].b))*double(rad[s]);
            if(U[m][s].nonzero() && v>best){best=v;a=m;j=s;}
        }
        if(a<0)break;
        if(a!=k)for(int l=0;l<6;l++){
            I u=U[a][l];U[a][l]=U[k][l];U[k][l]=u;
        }
        I lead=U[k][j];
        I scale=lead.a>0?I(1)/lead:I(-1)/(-lead);
        for(int l=0;l<6;l++)U[k][l]=U[k][l]*scale;
        U[k][j]=1;
        used[j]=true;
        for(int l=0;l<4;l++)if(l!=k){
            I z=U[l][j];
            for(int s=0;s<6;s++)U[l][s]=U[l][s]-z*U[k][s];
            U[l][j]=0;
            I v=U[l][5];for(int s=0;s<5;s++)v=v+U[l][s]*I(-rad[s],rad[s]);
            if(v.nonzero()){return -1;}
        }
        I w=c.x[j]-U[k][5];
        for(int s=0;s<5;s++)if(s!=j)
            w=w-U[k][s]*I(-rad[s],rad[s]);
        if(bad)return 0;
        b.x[j].a=mx(b.x[j].a,w.a);b.x[j].b=mn(b.x[j].b,w.b);
        if(b.x[j].a>b.x[j].b){return -1;}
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
    if(good && b.x[0].a>0 && b.x[0].b<7*S && b.x[1].a>ZR.a && b.x[1].b<ZR.b)
        return extras(b,e,K,bound)?1:0;
    return 0;
}
inline void dump(const Box& b,int depth){
    printf("%lld / %lld | %lld %lld | %d %d | ",tested,regular,retry,oversize,depth,depthmax);
    for(I x:b.x)printf("[%.9g,%.9g] ",(double)x.a/S,(double)x.b/S);
    printf("\n");
}
inline double scale(int i){return mode==3?(i==0?1:i==1?.15:i==4?1:3):(i==4?.35:1);}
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

void run(int m,int i){
    mode=m;pos=i;
    tested=regular=retry=oversize=0;depthmax=0;
    ZR=mode==3?I(2155,2225)/I(100):I(1001,1009)/I(1000);
    int a=mode==3?100:mode==2?0:-95;
    int b=mode==3?270:mode==2?40:30;
    for(int p=a;p<b;p++){
        I u=I(p,p+1)/I(100);
        Box box{{I(0,7),ZR,I(0,1),I(0,1),u}};
        check(!bad,"initial box");
        search(box,0);
    }
    printf("mode %d min %d: %lld boxes, %lld regular, %lld retries, %lld overflow splits, depth %d\n",
        mode,pos+1,tested,regular,retry,oversize,depthmax);

}
int main(int argc,char**argv){
    init();
    check(argc==1||argc==2,"no argument or one mode");
    int only=argc==2?atoi(argv[1]):-1;
    check(only==-1||only==0||only==2||only==3,"mode");
    int modes[]={0,2,3};
    for(int m:modes)if(only==-1||m==only)for(int i=1;i<=3;i++)run(m,i);
    printf("all requested charts passed\n");
}
