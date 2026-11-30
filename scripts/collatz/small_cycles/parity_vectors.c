#include <stdio.h>
typedef __int128 i128;
int main(){ for(int m=1;m<=27;m++){ long found=0,small=0;
  for(unsigned long long v=0;v<(1ULL<<m);v++){ // bit j = parity of step j
    i128 O=0; int u=0;
    for(int j=0;j<m;j++) if(v>>j&1){ O=3*O+((i128)1<<j); u++; }
    i128 p3=1; for(int i=0;i<u;i++)p3*=3; i128 d=((i128)1<<m)-p3;
    if(d<=0||O%d) continue; i128 x=O/d; if(x<=0) continue;
    i128 y=x; int ok=1; for(int j=0;j<m;j++){ int b=(int)(y&1); if(b!=(int)(v>>j&1)){ok=0;break;} y=b?(3*y+1)/2:y/2; }
    if(!ok||y!=x) continue; found++;
    long long xx=(long long)x; int ce=xx==1?0:64-__builtin_clzll(xx-1);
    if(m<=ce){small++; printf("SMALL m=%d x=%lld\n",m,xx);}
  }
  printf("m=%d positive integer cycles points=%ld small=%ld\n",m,found,small);}}
