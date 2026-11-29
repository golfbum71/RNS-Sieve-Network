"""Ternary cost of drops, runs and links (COLLATZ_NOTES section 48).
"""
import math
from fractions import Fraction
L=math.log(2,3)   # log3 2
def tl(x):
    n=0
    while x: x//=3; n+=1
    return n
def v2(n):
    k=0
    while n%2==0: n//=2; k+=1
    return k
def is_pow3(m):
    while m%3==0: m//=3
    return m==1
# 1) drop cost: h halvings from y cost exactly ceil(h*log3 2 - p) ternary digits, p = frac(log3 y)
ok=True
for y in range(2,400000):
    h=v2(y)
    if h==0: continue
    cost=tl(y)-tl(y>>h); p=math.log(y,3)%1
    ok &= cost==math.ceil(h*L-p-1e-12)
print("drop of h halvings costs ceil(h log3 2 - p) ternary digits:",ok)
# 2) run gain: d odd steps from 2^d m - 1 gain d - floor(q + d log3 2) ternary digits, q = frac(log3 m) (m not a power of 3)
ok=True
for m in range(3,6000,2):
    if is_pow3(m): continue
    q=math.log(m,3)%1
    for d in range(1,30):
        gain=tl(3**d*m-1)-tl(2**d*m-1)
        ok &= gain==d-math.floor(q+d*L+1e-12)
print("run of d odd steps gains d - floor(q + d log3 2) ternary digits:",ok)
# 3) table: for each run length d and drop length h, the possible ternary changes of the link over all clock positions q
print("possible ternary change of a link (run d, drop h), over every clock position of m:")
qs=[i/20000 for i in range(20000)]
print("      "+" ".join(f"h={h:<6}" for h in range(1,7)))
for d in range(1,9):
    row=[]
    for h in range(1,7):
        vals=sorted({d-math.floor(q+d*L)-math.ceil(h*L-q) for q in qs})
        row.append(",".join(f"{v:+d}" for v in vals))
    print(f"d={d}:  "+" ".join(f"{r:<8}" for r in row))
from collections import Counter
bad=0; links=0; kind=Counter()
for n in range(3,300000,2):
    x=n
    while x>=n or x==n:
        d=v2(x+1); m=(x+1)>>d; top=3**d*m-1; h=v2(top); x2=top>>h
        ch=tl(x2)-tl(x); lo=math.floor(d-(d+h)*L)
        bad += ch not in (lo,lo+1); links+=1
        if 3**(d+1)<2**(d+h): kind['forced loss']+=1
        elif 3**(d-1)>2**(d+h): kind['forced gain']+=1
        else: kind['clock decides']+=1
        x=x2
        if x<n: break
print("links on trips to the tide:",links,"  ternary change outside the two neighbours of d-(d+h)log3 2:",bad)
print("links by kind:",dict(kind))
