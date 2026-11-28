"""No ending forces a pioneer (notes section 34): for an odd ending, choose the
next digits so the path first halves below its start, then climbs above
everything before; the number it dropped to is smaller and shares its highest
odd value. Builds and checks such a number for 1,200 random endings."""
import random
from fractions import Fraction as F
def T(x): return (3*x+1)//2 if x%2 else x//2
def Tn(x,n):
    for _ in range(n): x=T(x)
    return x
def construct(e,k):
    x=e; i=k
    # coefficient bookkeeping along the path: after i steps value ~ x*3^u/2^i
    u=sum(1 for t in range(k) if Tn(e,t)%2)
    pre=max(F(3**sum(1 for t in range(j) if Tn(e,t)%2),2**j) for j in range(k+1))
    def push(want_odd):
        nonlocal x,i,u
        # digit i decides the parity of step i+1 (carry law); pick the one we want
        for b in (0,1):
            c=x+(b<<i)
            if (Tn(c,i)%2==1)==want_odd: x=c; break
        i+=1; u+=want_odd
    while F(3**u,2**i) > F(1,8): push(False)          # phase 1: halve until well below the start
    while F(3**u,2**i) <= 4*pre: push(True)           # phase 2: climb until above everything before
    push(False)                                       # one halving so the top digit ends the climb
    return x
def check(x):
    # x is not a pioneer if its highest odd value comes after it has dropped below x:
    # the number it dropped to is smaller and reaches the same highest odd value
    v=x; dropped=None; best_before=x; best_after=0
    while v!=1:
        v=T(v) if True else v
        if dropped is None and v<x: dropped=v
        if v%2:
            if dropped is None: best_before=max(best_before,v)
            else: best_after=max(best_after,v)
    return dropped is not None and best_after>best_before, dropped
random.seed(7); bad=0; tested=0
for k in (6,10,14,18):
    for _ in range(300):
        e=random.randrange(1,2**k,2)
        x=construct(e,k)
        ok,w=check(x)
        tested+=1; bad+= (not ok) or (x%2**k!=e)
print("endings tested:",tested,"  constructions that failed:",bad)
e=0b11011; x=construct(e,5); print("example: ending 11011 ->",x,bin(x), check(x))
