"""Push transitions (COLLATZ_NOTES section 47): labels every step by its kind and its
binary and ternary digit changes, and tabulates which label can follow which.
"""
# Along every path, label each step by (kind, binary push?, ternary push?) and tabulate transitions.
from collections import Counter
def tl(x):
    n=0
    while x: x//=3; n+=1
    return n
def label(x):
    L=x.bit_length(); L3=tl(x)
    if x%2:
        y=(3*x+1)//2; return ('O', y.bit_length()-L, tl(y)-L3), y
    y=x//2; return ('H', y.bit_length()-L, tl(y)-L3), y
trans=Counter(); seen=set()
for n in range(3,300000,2):
    x=n; prev=None
    while x!=1:
        if x in seen and prev is None: break
        lab,y=label(x)
        if prev: trans[(prev,lab)]+=1
        seen.add(x); prev=lab; x=y
        if x in seen: break
states=sorted({a for a,b in trans}|{b for a,b in trans})
name=lambda s: f"{s[0]}{s[1]:+d}{s[2]:+d}"
print("states (kind O=odd H=halve, binary change, ternary change):",[name(s) for s in states])
print("transition counts (row = this step, column = next step):")
print(" "*7+" ".join(f"{name(s):>8}" for s in states))
for a in states:
    print(f"{name(a):>7}"+" ".join(f"{trans[(a,b)]:>8}" for b in states))
