"""Fair block at every depth (COLLATZ_NOTES section 51): over every aligned block of 4^k hub
indices, k hub steps change the total by the same amount D_k, whatever the block; the
average slope over a block is exactly 1.
"""
# Fair block at depth k: over a full block of 4^k consecutive indices starting at a multiple of 4^k,
# the sum after k hub steps minus the sum before. Is it the same for every block?
from fractions import Fraction
def hub(n):
    if n%2==0: return 3*n//2
    if n%4==1: return (3*n+1)//4
    return (n+1)//4
def it(n,k):
    for _ in range(k): n=hub(n)
    return n
for k in range(1,9):
    B=4**k
    ds=set()
    for a in range(0,6):
        blk=range(a*B,(a+1)*B)
        ds.add(sum(it(n,k) for n in blk)-sum(blk))
    # also blocks of size 2^(2k) are 4^k; try half-size 2^(2k-1)
    B2=2**(2*k-1); ds2=set()
    for a in range(0,6):
        blk=range(a*B2,(a+1)*B2)
        ds2.add(sum(it(n,k) for n in blk)-sum(blk))
    print(f"k={k}: block 4^k={B}: sum after - sum before = {sorted(ds)}   (half-size blocks: {sorted(ds2)[:4]}{'...' if len(ds2)>4 else ''})")

    if n%2==0: return 3*n//2
    if n%4==1: return (3*n+1)//4
    return (n+1)//4
def it(n,k):
    for _ in range(k): n=hub(n)
    return n
import random
for k,blocks in ((1,range(200)),(2,range(200)),(3,range(100)),(4,range(60)),(5,range(30)),(6,list(range(8))+[1000,123456])):
    B=4**k; ds={sum(it(n,k) for n in range(a*B,(a+1)*B))-sum(range(a*B,(a+1)*B)) for a in blocks}
    print(k, sorted(ds))
# the constant per pattern: verify the reason. Over n mod 4^k the k-step pattern uses b bits; each pattern's class
# is r + 2^b t; hubIter^k is affine on it with slope P = product of multipliers; average of P over the block is 1.
from fractions import Fraction
for k in range(1,7):
    B=4**k; tot=Fraction(0)
    for n in range(B):
        # slope of n -> hubIter^k(n) on n's class: compare n and n + 4^k (same pattern)
        tot+=Fraction(it(n+4**k*1,k)-it(n,k),4**k)
    print("k=%d average slope over a block:"%k, tot/B)
