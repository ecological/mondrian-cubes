// Audit of the axis stage, independent of the forward generator and divisors.
// g++ -O3 -std=c++17 recount.cpp -lgmpxx -lgmp -o recount
// ./recount path/to/generated/q_files 14   (up to 15)
// Requires 64-bit long, __int128 and extended long double for the largest n.
#ifdef NDEBUG
#error Assertions must be enabled
#endif
#include <bits/stdc++.h>
#include <gmpxx.h>
using namespace std;
using Z=__int128;
constexpr int B=18;
static_assert(sizeof(long)>=8);
long D;
int n,m;
long graphs,refined;
int live[B]; // negative if this source must reach two different targets
int E[B][B];
struct Arc{int from,to,count;};
Arc edge[B];
int sizeE;
set<vector<long>> pool;

// Round a proposal and bound errors exactly, using the denominator grid only.
// Return false if further precision is required, never as a reason to reject.
template<class T>bool certify(T *x){
    constexpr long S=100000000000000000L;
    long a[B]={},y[B]={};
    Z grad[B]={};
    for(int i=0;i<=m+1;i++){
        if(!(0<=x[i]&&x[i]<=1))return false;
        a[i]=lround(x[i]*S);
    }
    assert(a[0]==0 && a[m+1]==S);
    for(int i=0;i<sizeE;i++){
        auto [u,v,c]=edge[i];
        long w=a[v]-a[u];
        if(w<S/100)return false;
        Z p=(Z(S)*S/w)*c;
        grad[u]-=p;grad[v]+=p;
    }
    Z R=2*n;
    for(int i=1;i<=m;i++)R+=grad[i]<0?-grad[i]:grad[i];
    if(R>S)return false;
    y[m+1]=D;
    bool ambiguous=false;
    for(int i=1;i<=m;i++){
        if(a[i]<=m*R || a[i]+m*R>=S)return false;
        long lo=((a[i]-m*R)*D+S-1)/S,hi=(a[i]+m*R)*D/S;
        if(lo>hi)return true; // no grid coordinate could be this close
        if(lo!=hi)ambiguous=true;
        y[i]=lo;
    }
    if(ambiguous)return false;
    for(int i=1;i<=m+1;i++)if(y[i]<=y[i-1])return true;
    vector<long> widths;
    mpq_class sums[B];
    for(int i=0;i<sizeE;i++){
        auto [u,v,c]=edge[i];
        long w=y[v]-y[u];
        if(w*n<=D)return true;
        mpq_class f=mpq_class(c)/w;
        sums[u]-=f;sums[v]+=f;
        widths.insert(widths.end(),c,w);
    }
    for(int i=1;i<=m;i++)if(sums[i]!=0)return true;
    sort(widths.begin(),widths.end());
    pool.insert(widths);
    return true;
}

// Newton with a Cholesky factorization. No exclusion depends on convergence.
template<class T>bool try_graph(){
    T x[B]={},d[B]={};
    for(int i=1;i<=m+1;i++)x[i]=T(i)/(m+1);
    for(int rep=0;rep<40;rep++){
        T h[B][B],r[B]={};
        for(int i=1;i<=m;i++)fill(h[i]+1,h[i]+i+1,T(0));
        for(int i=0;i<sizeE;i++){
            auto [u,v,c]=edge[i]; T w=T(1)/(x[v]-x[u]),z=c*w;
            r[u]-=z;r[v]+=z;
            if(u)h[u][u]+=z*w;
            if(v<=m)h[v][v]+=z*w;
            if(u&&v<=m)h[v][u]-=z*w;
        }
        for(int i=1;i<=m;i++){
            h[i][i]=T(1)/sqrt(h[i][i]);
            r[i]*=h[i][i];
            for(int j=i+1;j<=m;j++){
                h[j][i]*=h[i][i];
                r[j]-=r[i]*h[j][i];
                for(int k=i+1;k<=j;k++)h[j][k]-=h[j][i]*h[k][i];
            }
        }
        T z=0,scale=1;
        for(int i=m;i>=1;i--){
            for(int j=i+1;j<=m;j++)r[i]-=d[j]*h[j][i];
            d[i]=r[i]*h[i][i]; z=max(z,abs(d[i]));
        }
        for(int i=0;i<sizeE;i++){
            auto [u,v,c]=edge[i];
            scale=max(scale,T(1.5)*(d[u]-d[v])/(x[v]-x[u]));
        }
        for(int i=1;i<=m;i++)x[i]+=d[i]/scale;
        if(z<5*numeric_limits<T>::epsilon())break;
    }
    return certify(x);
}
void screen(){
    graphs++;
    sizeE=0;
    for(int v=1;v<=m+1;v++)for(int u=0;u<v;u++)
        if(E[u][v])edge[sizeE++]={u,v,E[u][v]};
    if(!try_graph<double>()){
        refined++;
        bool ok=try_graph<long double>();
        assert(ok);
    }
}
// Sweep the levels, deciding which already open edges end, then how many start.
// Incoming counts from different source levels are chosen separately.
void sweep(int t,int source,int ending,int distinct,int active,int spare){
    if(t==m+1){
        if(spare||active<2)return;
        for(int i=0;i<t;i++){
            if(live[i]<0)return;
            E[i][t]=live[i];
        }
        screen(); return;
    }
    if(source<t){
        int g=live[source];
        for(int k=0;k<=abs(g)-(g<0);k++){
            live[source]=k?abs(g)-k:g;
            E[source][t]=k;
            sweep(t,source+1,ending+k,distinct+(k>0),active,spare);
        }
        live[source]=g;
        return;
    }
    if(ending==0||ending==active)return;
    for(int h=1;h<=spare-(m-t);h++){
        if(h==1 && distinct==1 && ending<=4)continue;
        live[t]=(ending==1 && h<=4)?-h:h;
        sweep(t+1,0,0,0,active-ending+h,spare-h);
    }
}
int main(int argc,char**argv){
    assert(argc>=3);
    int last=stoi(argv[2]);assert(4<=last && last<=15);
    for(n=argc>=4?stoi(argv[3]):4;n<=last;n++){
        D=1;for(int i=1;i<=n;i++)D*=i;
        for(m=1;3*m<=2*n-4;m++){
            pool.clear();graphs=refined=0;
            for(int h=2;h<=n-m;h++){
                live[0]=h;
                sweep(1,0,0,0,h,n-h);
            }
            string name=string(argv[1])+"/q_"+to_string(n)+"_"+to_string(m);
            ifstream in(name);assert(in);
            auto j=pool.begin();
            for(string line;getline(in,line);){
                istringstream row(line);
                vector<long> key;
                for(long v;row>>v;)key.push_back(v);
                assert(j!=pool.end() && key==*j);
                ++j;
            }
            assert(j==pool.end());
            cout<<n<<" "<<m<<" "<<graphs<<" "<<pool.size()<<" "<<refined<<" "<<fixed<<setprecision(3)<<double(clock())/CLOCKS_PER_SEC<<endl;
        }
    }
}
