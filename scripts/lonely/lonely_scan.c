// For a set of n speeds (field N=n+1): scan reduced times k/m, m<=M.
// lonely: for every v, r=(v*k)%m, N*r>=m && N*(m-r)>=m.
// Output per set: first prime-denominator lonely time, field-size lonely time (m=N),
// first team lonely time (two speeds at the same place: m | (a-b)k), min denominator lonely,
// and the best margin (min over v of min(r,m-r)/m) over all scanned times.
#include <stdio.h>
#include <stdlib.h>
static int isprime(int p){if(p<2)return 0;for(int d=2;d*d<=p;d++)if(p%d==0)return 0;return 1;}
static int g(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
int main(int argc,char**argv){
  int M=atoi(argv[1]); int n; long long v[64];
  while(scanf("%d",&n)==1){
    for(int i=0;i<n;i++)if(scanf("%lld",&v[i])!=1)return 1;
    int N=n+1;
    int pm=0,pk=0,fk=0,tm=0,tk=0,mm=0,mk=0; double best=0; int bm=0,bk=0; long lonely_count=0;
    for(int m=2;m<=M;m++){
      int pr=isprime(m);
      for(int k=1;k<m;k++){
        if(g(k,m)!=1)continue;
        int ok=1; long long mn=m;
        for(int i=0;i<n&&ok;i++){long long r=((v[i]%m)*k)%m; if(r<0)r+=m;
          if((long long)N*r<m||(long long)N*(m-r)<m)ok=0; long long d=r<m-r?r:m-r; if(d<mn)mn=d;}
        if(!ok)continue;
        lonely_count++;
        double mar=(double)mn/m; if(mar>best){best=mar;bm=m;bk=k;}
        if(!mm){mm=m;mk=k;}
        if(pr&&!pm){pm=m;pk=k;}
        if(m==N&&!fk)fk=k;
        if(!tm){ // team: two speeds same residue
          int team=0;
          for(int i=0;i<n&&!team;i++)for(int j=i+1;j<n&&!team;j++){
            long long d=((v[i]-v[j])%m*k)%m; if(d==0)team=1;}
          if(team){tm=m;tk=k;}
        }
      }
    }
    printf("first=%d/%d prime=%d/%d field=%d/%d team=%d/%d best=%.5f at %d/%d count=%ld\n",
      mk,mm,pk,pm,fk,fk?N:0,tk,tm,best,bk,bm,lonely_count);
    fflush(stdout);
  }
}
