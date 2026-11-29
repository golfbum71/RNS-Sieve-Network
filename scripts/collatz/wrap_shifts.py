"""Where the +1s move a ternary wrap (COLLATZ_NOTES section 48): mismatches between the
start's ternary clock and the actual wraps, where they sit, and their net effect.
"""
# The steps where the +1s move a ternary wrap away from where the start's clock alone puts it.
import math
from collections import Counter
def lead3(x):
    while x>=3: x//=3
    return x
c3=1-math.log(2,3)
kinds=Counter(); pattern=Counter(); net_end=Counter(); where=Counter(); paired=0; unpaired=0
for n in range(3,200000,2):
    x=n; p0=math.log(n,3)%1; k=0; path=[]
    while x!=1:
        wrap = lead3(x)==2
        pred = math.floor(p0+c3*(k+1)) - math.floor(p0+c3*k) == 1
        path.append((x, x%2, wrap, pred))
        x = (3*x+1)//2 if x%2 else x//2; k+=1
    peak=max(range(len(path)), key=lambda i: path[i][0])
    tide=next((i for i,(v,_,_,_) in enumerate(path) if v<n and i>0), len(path))
    W=P=0
    for i,(v,odd,wr,pr) in enumerate(path):
        W+=wr; P+=pr
        if wr!=pr:
            kinds[('odd' if odd else 'halving', 'early wrap' if wr else 'missed wrap')]+=1
            where['before peak' if i<peak else ('peak to tide' if i<tide else 'after tide')]+=1
        if i==tide-1: net_end[W-P]+=1   # extra wraps the +1s produced by the tide
    # pairing: each early wrap followed at once by a missed one?
    for i in range(len(path)-1):
        if path[i][2] and not path[i][3]:
            if (not path[i+1][2]) and path[i+1][3]: paired+=1
            else: unpaired+=1
print("mismatched steps by kind:",dict(kinds))
print("early wraps followed immediately by the missed one (a one-step shift):",paired,"  not:",unpaired)
print("extra ternary wraps the +1s have produced by the time of the tide:",dict(net_end))
print("where the mismatches sit:",dict(where))
ex=[]; small=Counter()
for n in range(3,200000,2):
    x=n; p0=math.log(n,3)%1; k=0; W=P=0
    while True:
        wrap = lead3(x)==2
        pred = math.floor(p0+c3*(k+1)) - math.floor(p0+c3*k) == 1
        W+=wrap; P+=pred
        if wrap!=pred: small[min(x.bit_length(),12)]+=1
        x = (3*x+1)//2 if x%2 else x//2; k+=1
        if x<n: break
    if W!=P: ex.append((n,W-P))
print("paths whose ternary count at the tide differs from the clock prediction:",ex)
print("mismatches before the tide, by binary length of the number at that step (12 = 12 or more):",sorted(small.items()))
