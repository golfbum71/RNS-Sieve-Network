"""Shadows of the negative cycles: lifetime, conversion, and two-base agreement
(COLLATZ_NOTES section 45). Uses the one-digit step.
"""
# Shadows of the negative cycles under the one-digit step T (odd x -> (3x+1)/2, even x -> x/2).
from collections import Counter
T=lambda x: x//2 if x%2==0 else (3*x+1)//2
def cyc(a):
    c=[a]; x=T(a)
    while x!=a: c.append(x); x=T(x)
    return c
C={a:cyc(a) for a in (-1,-5,-17)}
members=[(a,b) for a in C for b in C[a]]
def v(n,p):
    if n==0: return 10**9
    k=0
    while n%p==0: n//=p; k+=1
    return k
def depth2(x):  # longest binary agreement with any negative-cycle member
    return max(((v(x-b,2),a,b) for a,b in members))
def depth3(x):
    return max(((v(x-b,3),a,b) for a,b in members))
# 1) lifetime law: x follows the cycle of b for exactly v2(x-b) steps (checked), positive x => finite
ok=True
for x in range(1,200000):
    for a,b in members:
        d=v(x-b,2)
        y,z=x,b
        for i in range(d):
            ok &= (y%2==z%2); y,z=T(y),T(z)
        ok &= (y%2!=z%2)
print("x copies b's steps for exactly v2(x-b) steps, then differs (x<200000, all members):",ok)
# 2) the conversion law across a shadow: x-b = 2^d m  ->  after d steps  x'-b' = 3^U m  (b' where the cycle stands)
ok=True
for x in range(1,100000):
    d,a,b=depth2(x)
    y,z,U=x,b,0
    for i in range(d):
        U+= y%2; y,z=T(y),T(z)
    m=(x-b)>>d
    ok &= (y-z==3**U*m)
print("after a shadow of length d: x'-b' = 3^(odd steps) * m, same odd m:",ok)
# 3) at each break: binary agreement vs ternary agreement along long paths
mx=Counter(); worst=[]
for n in range(3,1000000,2):
    x=n; steps=0
    while x>=n or steps==0:
        d2=depth2(x)[0]; d3=depth3(x)[0]
        mx[min(d2,d3)]+=1
        if min(d2,d3)>=8: worst.append((n,x,d2,d3))
        x=T(x); steps+=1
print("steps (all paths to the tide, starts < 1e6) by min(binary agreement, ternary agreement):",sorted(mx.items()))
print("cases with both at least 8:",worst[:6])
