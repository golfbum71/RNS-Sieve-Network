#include <stdio.h>
#include <stdlib.h>
typedef unsigned __int128 u128;
int main(int c,char**v){ unsigned long long N=strtoull(v[1],0,10); long hitsC=0,hitsB=0;
 for(unsigned long long x=1;x<=N;x++){
   int ce=64-__builtin_clzll(x-1|0); if(x==1) ce=0; // ceil log2 x = bitlen(x-1)
   int bl=64-__builtin_clzll(x);               // bit length
   u128 y=x; for(int m=1;m<=bl;m++){ y=(y&1)?(3*y+1)/2:y/2;
     if(y==x){ if(m<=ce){hitsC++;printf("CEIL hit x=%llu m=%d\n",x,m);} else {hitsB++;printf("BITLEN-only hit x=%llu m=%d\n",x,m);} } }
 }
 printf("N=%llu ceil-hits=%ld bitlen-only-hits=%ld\n",N,hitsC,hitsB);}
