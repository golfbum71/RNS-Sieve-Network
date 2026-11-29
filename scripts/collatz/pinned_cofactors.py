"""Double pinning of the run cofactors (COLLATZ_NOTES section 46): checks that each
odd cofactor m has its binary ending fixed by the runs around it and its ternary
ending fixed by the run before, counts links where m lies below its window, and
prints the excess bits along slow paths.
"""
# Each odd cofactor m sits between runs: (d_prev, h_prev) before it, (d, h, d') at and after it.
# Claim: m's last (h+d') binary digits are fixed by d and h:  m = (1-2^h) * 3^(-d)  mod 2^(h+d')
#        m's last d_prev ternary digits are fixed by h_prev and d: m = (2^hp - 1) * 2^-(hp+d) mod 3^dp
# so m is pinned modulo W = 2^(h+d') * 3^(d_prev); if m < W it is determined by the run numbers alone.
import math
from collections import Counter
def v2(n):
    k=0
    while n%2==0: n//=2; k+=1
    return k
def chain(x):
    out=[]
    while x!=1:
        d=v2(x+1); m=(x+1)>>d; top=3**d*m-1; h=v2(top); out.append((d,m,h)); x=top>>h
    return out
bad=0; links=0; pinned=0; free=Counter()
slow=[27,703,10087,35655,270271,362343,381727,626331]
for n in list(range(3,20001,2)):
    R=chain(n)
    for i in range(1,len(R)-1):
        dp,_,hp=R[i-1]; d,m,h=R[i]; d2=R[i+1][0]
        A=((1-2**h)*pow(3,-d,2**(h+d2)))%2**(h+d2)
        B=((2**hp-1)*pow(2,-(hp+d),3**dp))%3**dp
        bad += (m%2**(h+d2)!=A) or (m%3**dp!=B)
        W=2**(h+d2)*3**dp; links+=1; pinned += m<W
print("links checked:",links," pinning rule fails:",bad," links where m is below its window (fully determined):",pinned)
for n in slow:
    R=chain(n); fb=[]
    for i in range(1,len(R)-1):
        dp,_,hp=R[i-1]; d,m,h=R[i]; d2=R[i+1][0]
        fb.append(round(math.log2(m)-((h+d2)+dp*math.log2(3)),1))
    above=[f for f in fb if f>0]
    print(f"{n}: {len(R)} runs; links with m above its window: {len(above)}; largest excess bits {max(fb) if fb else None}")
for n in (27,626331):
    R=chain(n); fb=[]
    for i in range(1,len(R)-1):
        dp,_,hp=R[i-1]; d,m,h=R[i]; d2=R[i+1][0]
        fb.append(round(math.log2(m)-((h+d2)+dp*math.log2(3)),1))
    print(n,"excess bits link by link:",fb)
