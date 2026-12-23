// Enumerate candidate one-axis length lists for minimum rational box dissections.
// All eliminations are certified by integer checks. Run with assertions.
#ifdef NDEBUG
#error Please enable assertions.
#endif
#include<bits/stdc++.h>
using namespace std;
using ll=long long;
using i128=__int128;
constexpr int M=24; // Run only for 4 through 15.
int n,m,N;
int e[M][M],in[M],out[M];
ll cnt[20];
ll D;
i128 H;
vector<ll> allowed;
// If v/D is a normalized side, v divides H=D*n!
// and lies strictly above D/n and at most D.
void init(){
   auto fac=[](int h){ll v=1;for(int i=2;i<=h;i++)v*=i;return v;};
   D=fac(n);
   H=i128(D)*D;
   allowed={1};
   i128 W=H;
   for(int i=2;i<=n;i++){
     int k=allowed.size();
     for(ll a=1;W%i==0;W/=i){
       a*=i;
       for(int j=0;j<k;j++)if(i128(a)*allowed[j]<=D)allowed.push_back(a*allowed[j]);
     }
   }
   assert(W==1);
   sort(allowed.begin(),allowed.end());
   allowed.erase(allowed.begin(),upper_bound(allowed.begin(),allowed.end(),D/n));
   cout<<"n="<<n<<" scale="<<D<<" admissible lengths="<<allowed.size()<<endl;
}
set<vector<ll>> spectra;
// Return false only for an exact, integer-certified contradiction.
bool numerical(){
 const ll S=1000000000000000LL;
 double x[M]={},dx[M]={};
 int a[M],b[M],c[M],r=0;
 for(int i=0;i<=N;i++){
   x[i]=double(i)/N;
   for(int j=i+1;j<=N;j++)if(e[i][j])a[r]=i,b[r]=j,c[r++]=e[i][j];
 }
 for(int iter=0;iter<50;iter++){
   double h[M][M];
   for(int i=0;i<=N;i++){fill(h[i],h[i]+N+1,0.0);}
   for(int k=0;k<r;k++){
      int i=a[k],j=b[k];double y=1/(x[j]-x[i]),u=c[k]*y,w=u*y;
      // lower triangular Hessian and augmented rhs stored in h[*][N]
      h[i][i]+=w;h[j][j]+=w;h[j][i]-=w;
      h[i][N]-=u;h[j][N]+=u;
   }
   for(int i=1;i<N;i++){
      double f=1/h[i][i];
      for(int j=i+1;j<N;j++)if(h[j][i]){
         double v=h[j][i]*f;
         for(int k=i+1;k<=j;k++)h[j][k]-=h[k][i]*v;
         h[j][N]-=h[i][N]*v;
      }
   }
   double err=0;
   for(int i=m;i>=1;i--){
     double y=h[i][N];
     for(int j=i+1;j<N;j++)y-=dx[j]*h[j][i];
     dx[i]=y/h[i][i];err=max(err,abs(dx[i]));
   }
   if(err<1.e-13)break;
   double dilation=1;
   for(int k=0;k<r;k++)dilation=max(dilation,1.2*(dx[a[k]]-dx[b[k]])/(x[b[k]]-x[a[k]]));
   for(int i=1;i<=m;i++)x[i]+=dx[i]/dilation;
 }
 ll t[M],g[M]={};
 for(int i=0;i<=N;i++){assert(x[i]>=0&&x[i]<=1);t[i]=llround(x[i]*S);}
 assert(t[0]==0&&t[N]==S);
 for(int k=0;k<r;k++){
   ll len=t[b[k]]-t[a[k]];
   assert(len>=S/(n+5));
   ll v=ll(i128(S)*S/len)*c[k];
   g[a[k]]-=v;g[b[k]]+=v;
 }
 ll R=2*n;
 for(int i=1;i<=m;i++)R+=abs(g[i]);
 assert(R<=10000000LL);
 for(int i=0;i<N;i++)if(t[i]>t[i+1]+2*m*R)return false;
 cnt[3]++;
 ll potential[M]={};
 i128 gradient[M]={};
 vector<ll> lengths;
 for(int k=0;k<r;k++){
   const ll guess=t[b[k]]-t[a[k]], delta=2*m*R;
   ll low=ll((i128(guess-delta)*D+S-1)/S);
   ll high=ll(i128(guess+delta)*D/S);
   auto it=lower_bound(allowed.begin(),allowed.end(),low);
   if(it==allowed.end()||*it>high)return false;
   assert(it+1==allowed.end()||it[1]>high);
   ll v=*it;
   if(potential[b[k]]&&potential[b[k]]!=potential[a[k]]+v)return false;
   potential[b[k]]=potential[a[k]]+v;
   i128 w=H/v*c[k];gradient[a[k]]-=w;gradient[b[k]]+=w;
   for(int i=0;i<c[k];i++)lengths.push_back(v);
 }
 if(potential[N]!=D)return false;
 for(int i=1;i<N;i++)if(gradient[i]!=0 ||potential[i]<=potential[i-1])return false;
 sort(lengths.begin(),lengths.end());
 spectra.insert(lengths);return true;
}
void graph(){
 cnt[0]++;
 // quotient order reversal
 for(int i=0;i<N;i++)for(int j=i+1;j<=N;j++){
    if(e[i][j]<e[N-j][N-i])return;
    if(e[i][j]>e[N-j][N-i])goto ok;
 }
 ok:
 cnt[1]++;
 if(numerical())cnt[2]++;
}
// At process(i), left is the total number of edges yet to originate
// at i or later. active is the number crossing the preceding open slab.
void process(int i,int left,int active);
// Distribute k remaining outgoing edges over j through N.
// nf and nc count distinct predecessor and successor vertices.
void dist(int i,int j,int k,int left,int active,int nc,int nf){
 if(j==N){
   nc+=(k>0);
   const int h=out[i];
   // One rectangle cannot be partitioned into 2 to 4 equal-area
   // rectangles of different ordered shapes. See Section 3 of the preprint.
   if(i>0&&nc==1&&nf==1){
     if((h==1&&in[i]<=4)||(in[i]==1&&h<=4))return;
   }
   e[i][j]=k;in[j]+=k;
   if(i==m){
     if(left==0&&in[N]>=2)graph();
   }else{
    if(in[N]+left>=2 && in[i+1]>0){
     int missing=0;
     for(int u=i+1;u<=m;u++){
       missing+=(in[u]==0);
     }
     // each future vertex needs an edge out, and if incoming degree is 0 or 1,
     // at least another edge in or out. Each unassigned edge can pay for both ends.
     if(left>=m-i&&left>=missing+max(0,2-in[N])
        &&2*left>=3*(m-i)-(active-in[N])+max(0,2-in[N]))
       process(i+1,left,active);
    }
   }
   in[j]-=k;e[i][j]=0;return;
 }
 int low=(j==i+1&&!in[j])?1:0;
 int high=k;

 for(int v=low;v<=high;v++){
   e[i][j]=v;in[j]+=v;
   dist(i,j+1,k-v,left,active,nc+(v>0),nf);
   in[j]-=v;
 }
 e[i][j]=0;
}
void process(int i,int left,int active){
 int nf=0;
 if(i){
  if(active<=in[i])return; // A complete cut.
  for(int j=0;j<i;j++)nf+=(e[j][i]>0);
 }
 // Internal degree >=3 and at least two pieces in each open slab.
 int mn=i?max({1,3-in[i],2-active+in[i]}):2;
 int mx=i?left-(m-i):left-m;
 if(i==m)mn=max(mn,left);
 for(int h=mn;h<=mx;h++){
   out[i]=h;
   dist(i,i+1,h,left-h,active-in[i]+h,0,nf);
 }
}

int main(int argc,char**argv){
 for(int i=1;i<argc;i++){
 n=atoi(argv[i]); assert(n>=4&&n<=15);
 init();
 for(m=1;m<=(2*n-4)/3;m++){
   if(getenv("PART") && (m%2)!=atoi(getenv("PART")))continue;
   N=m+1;
   fill(cnt,cnt+20,0);spectra.clear();process(0,n,0);
   ofstream out("q_"+to_string(n)+"_"+to_string(m));
   for(auto& s:spectra){for(ll v:s)out<<v<<" ";out<<"\n";}
   assert(out);
   cout<<"n="<<n<<" m="<<m<<" generated="<<cnt[0]<<" reversal="<<cnt[1]<<" grid="<<cnt[3]<<" admissible="<<cnt[2]<<" spectra="<<spectra.size()<<" time="<<float(clock())/CLOCKS_PER_SEC<<endl;
 }
 }
}
