"""Base 6 splits into base 2 and base 3 (notes section 36): the three hub moves
in base 6, the move sequence fixed by base-2 digits alone, and the base-3 digits
afterwards fixed by the moves."""
import random
def hub(n):  # hub map on the index n of 6n-2
    if n%2==0: return 3*n//2, "x9/6"
    if n%4==1: return (3*n+1)//4, "x27+9/36"
    return (n+1)//4, "x9+9/36"
# 1. the three moves in base 6 are exact: multiply by a power of 3, add, drop base-6 digits
bad=0
for _ in range(100000):
    n=random.randrange(1,10**15)
    v,_=hub(n)
    w = 9*n//6 if n%2==0 else ((27*n+9)//36 if n%4==1 else (9*n+9)//36)
    ok_div = (9*n)%6==0 if n%2==0 else ((27*n+9)%36==0 if n%4==1 else (9*n+9)%36==0)
    if v!=w or not ok_div: bad+=1
print("base-6 moves exact:",bad==0)
# 2. the move sequence depends only on n's base-2 digits, never on its base-3 digits
def moves(n,L):
    out=[]
    for _ in range(L): n,m=hub(n); out.append(m)
    return out
L=8; bad2=bad3=0
for _ in range(20000):
    n=random.randrange(1,10**12)
    # same last 2L+2 binary digits, different everything else in base 3
    m=n+2**(2*L+2)*random.randrange(1,10**6)
    if moves(n,L)!=moves(m,L): bad2+=1
print("same base-2 ending -> same moves (8 moves):",bad2==0)
# 3. the base-3 digits after the moves are set by the moves (base-3 law in hub form)
from collections import defaultdict
seen=defaultdict(set)
for _ in range(50000):
    n=random.randrange(1,10**12); w=tuple(moves(n,6)); v=n
    for _ in range(6): v,_=hub(v)
    k=sum(1 for x in w if x!="x9+9/36")          # moves that multiply by 3
    if k>=3: seen[w].add(v%27)
print("move words with 3+ times-3 moves whose end leaves more than one remainder on division by 27:",sum(1 for s in seen.values() if len(s)>1),"of",len(seen))
