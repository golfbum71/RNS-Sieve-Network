"""Halvings against the ternary zones (COLLATZ_NOTES section 48): steps on trips to the
tide split by zone (leading ternary digit 2 or 1) and by kind.
"""
# Ternary race, step by step: Z = the number's leading ternary digit is 2 (upper zone), L = it is 1.
# odd on Z: +1 ternary digit; halving on L: -1; odd on L and halving on Z: 0.
from collections import Counter
def lead3(x):
    while x>=3: x//=3
    return x
tot=Counter(); bigtot=Counter()
for n in range(3,1000000,2):
    x=n
    while True:
        z = lead3(x)==2; odd = x%2==1
        key=('Z' if z else 'L', 'odd' if odd else 'halving')
        tot[key]+=1
        if x.bit_length()>=20: bigtot[key]+=1
        x = (3*x+1)//2 if odd else x//2
        if x<n: break
def show(name,c):
    T=sum(c.values()); Z=c[('Z','odd')]+c[('Z','halving')]; L=T-Z
    print(f"{name}: steps {T}; Z steps {Z/T:.4f}, L steps {L/T:.4f}")
    for zone,cnt in (('Z',Z),('L',L)):
        print(f"   on {zone}: odd {c[(zone,'odd')]/cnt:.4f}  halving {c[(zone,'halving')]/cnt:.4f}")
    H=c[('Z','halving')]+c[('L','halving')]
    print(f"   halvings: {H/T:.4f} of steps; of the halvings, on L (lose a ternary digit) {c[('L','halving')]/H:.4f}, on Z (free) {c[('Z','halving')]/H:.4f}")
    print(f"   gains (odd on Z) {c[('Z','odd')]}, losses (halving on L) {c[('L','halving')]}")
show("all trips to the tide, odd starts < 1,000,000",tot)
show("  only steps where the number has 20+ binary digits",bigtot)
