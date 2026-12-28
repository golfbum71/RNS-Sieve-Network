#include <stdio.h>
#include <stdlib.h>
#define n 20
static int g(int a,int b){if(a<0)a=-a;if(b<0)b=-b;while(b){int t=a%b;a=b;b=t;}return a;}
static int M;
static double score(int*v){ // best margin over reduced k/m, m<=M ; 0 if none lonely
  double best=0; int N=n+1;
  for(int m=2;m<=M;m++)for(int k=1;k<m;k++){ if(g(k,m)!=1)continue;
    int mn=m,ok=1;
    for(int i=0;i<n;i++){int r=(int)(((long)((v[i]%m+m)%m)*k)%m); int d=r<m-r?r:m-r;
      if(N*d<m){ok=0;break;} if(d<mn)mn=d;}
    if(ok){double s=(double)mn/m; if(s>best)best=s;}}
  return best;}
static int valid(int*v){int G=0;for(int i=0;i<n;i++){if(v[i]==0)return 0;for(int j=0;j<i;j++)if(v[i]==v[j])return 0;G=g(G,v[i]);}return G==1;}
int main(int argc,char**argv){
  M=atoi(argv[1]); int R=atoi(argv[2]); int iters=atoi(argv[3]); srand(atoi(argv[4]));
  int v[n]; do{for(int i=0;i<n;i++)v[i]=1+rand()%R;}while(!valid(v));
  double s=score(v);
  for(int it=0;it<iters;it++){
    int w[n]; for(int i=0;i<n;i++)w[i]=v[i];
    int i=rand()%n; w[i]=1+rand()%R; if(rand()%4==0){int j=rand()%n; w[j]=1+rand()%R;}
    if(!valid(w))continue;
    double t=score(w); if(t<=s){s=t;for(int q=0;q<n;q++)v[q]=w[q];}
  }
  printf("%d",n);for(int i=0;i<n;i++)printf(" %d",v[i]);printf("   # %.5f\n",s);
}
