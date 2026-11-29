"""Crease laws (COLLATZ_NOTES section 47): whole-digit rules for the odd step and the
halving in base 2 and base 3, the digits a run adds, the clock law for the leading
digits of the run cofactors, and the two clock laws along every path.
"""
import math
from collections import Counter
from fractions import Fraction
L3=math.log2(3)
def v2(n):
    k=0
    while n%2==0: n//=2; k+=1
    return k
# (a) one odd step adds a binary digit exactly when x >= (2^(L+1)-1)/3  (L = bits of x): a top-digit rule
ok=all((((3*x+1)//2).bit_length()-x.bit_length()==1) == (3*x >= 2**(x.bit_length()+1)-1) for x in range(1,10**6,2))
print("odd step adds a digit exactly when x >= (2^(L+1)-1)/3:",ok)
# (b) a run: bits(3^d m - 1) - bits(2^d m - 1) = floor(d*log2 3 + frac(log2 m)) - d   (m odd, m>1)
ok=True
for m in range(3,4001,2):
    f=math.log2(m)%1
    for d in range(1,40):
        lhs=(3**d*m-1).bit_length()-(2**d*m-1).bit_length()
        ok &= lhs==math.floor(d*L3+f)-d
print("digits added by a run of d odd steps = floor(d log2 3 + frac(log2 m)) - d:",ok)
# (c) the top of m turns like a clock: frac(log2 m') = frac(log2 m) + d log2 3 (mod 1) + tiny, tiny = log2(1+(2^h-1)/(3^d m))
worst=0
for n in range(3,200001,2):
    x=n
    while x!=1:
        d=v2(x+1); m=(x+1)>>d; top=3**d*m-1; h=v2(top); x2=top>>h
        if x2==1: break
        d2=v2(x2+1); m2=(x2+1)>>d2
        pred=(math.log2(m)+d*L3+math.log2(1+(2**h-1)/(3**d*m)))%1
        err=abs(((math.log2(m2)-pred+0.5)%1)-0.5); worst=max(worst,err); x=x2
print("clock law, worst error over all links from odd starts < 200,000: %.2e"%worst)

def tl(x):  # number of base-3 digits
    n=0
    while x: x//=3; n+=1
    return n
def lead3(x):
    while x>=3: x//=3
    return x
ok_odd_b=ok_odd_t=ok_even_t=True; pairs_odd=Counter(); pairs_even=Counter()
for x in range(1,2*10**6):
    L=x.bit_length(); L3=tl(x)
    if x%2:
        y=(3*x+1)//2; db=y.bit_length()-L; dt=tl(y)-L3
        ok_odd_b &= (db==1) == (3*x >= 2**(L+1)-1)
        ok_odd_t &= (dt==1) == (lead3(x)==2)
        pairs_odd[(db,dt)]+=1
    else:
        y=x//2; db=y.bit_length()-L; dt=tl(y)-L3
        ok_even_t &= (dt==-1) == (lead3(x)==1)
        assert db==-1
        pairs_even[(db,dt)]+=1
print("odd step: binary digit added exactly when x >= (2^(L+1)-1)/3 (leading binary digits at least 1010...):",ok_odd_b)
print("odd step: ternary digit added exactly when the leading ternary digit is 2:",ok_odd_t)
print("halving: binary digit lost always; ternary digit lost exactly when the leading ternary digit is 1:",ok_even_t)
print("odd step (bits, trits) changes seen:",sorted(pairs_odd)," halving:",sorted(pairs_even))

def tl(x):
    n=0
    while x: x//=3; n+=1
    return n
def lead3(x):
    while x>=3: x//=3
    return x
c3=1-math.log(2,3)
l3_bad=l1_bad=l2_bad=0; steps=0
for n in range(3,200000,2):
    x=n; p0=math.log(n,3)%1; k=0; last_nonpush=False; prevwrap=False
    while x!=1:
        wrap = lead3(x)==2                       # ternary wrap on this step
        pred = math.floor(p0+c3*(k+1)) - math.floor(p0+c3*k)
        l2_bad += wrap != bool(pred); steps+=1
        l1_bad += prevwrap and wrap
        if x%2:
            push = 3*x >= 2**(x.bit_length()+1)-1
            l3_bad += last_nonpush and not push
            last_nonpush = not push
            x=(3*x+1)//2
        else: x//=2
        prevwrap=wrap; k+=1
print("steps checked:",steps)
print("L1 two ternary wraps on consecutive steps:",l1_bad)
print("L3 two binary non-pushes on consecutive odd steps (halvings in between allowed):",l3_bad)
print("L2 ternary wrap differs from the start's clock floor(p0 + 0.369 k):",l2_bad)
