"""The run-length budget (COLLATZ_NOTES section 49): for a fixed cofactor, which
continuations can follow a run of any length, and the exact shares of the next run length.
"""
# Fixed cofactor m, run length d. The S steps after the run's top (top = 3^d m - 1) depend only on
# top mod 2^S, i.e. on 3^d mod 2^S, i.e. on d mod 2^(S-2) (S >= 3). So over ALL run lengths d,
# at most 2^(S-2) patterns of the next S steps can ever follow a run of cofactor m.
from collections import Counter
def pattern(top,S):
    p=[]; x=top
    for _ in range(S):
        p.append(x&1); x = (3*x+1)//2 if x&1 else x//2
    return tuple(p)
for m in (1,5,7,13,27):
    row=[]
    for S in range(3,15):
        P=2**(S-2); M=2**S
        pats={pattern((pow(3,d,M)*m-1)%M + M*8,S) for d in range(S,S+P)}   # top mod 2^S, lifted (steps read only low digits)
        # check periodicity directly on true values for a few d
        row.append(f"S={S}:{len(pats)}/{2**(S-1)}")
    print(f"m={m}: distinct patterns of the next S steps over all run lengths, against all patterns starting with a halving:")
    print("   "+"  ".join(row))
# exact shares over one full period of d: next run length after the drop, for m = 1
S=24; P=2**(S-2); M=2**S
cnt=Counter()
for d in range(S,S+P):
    top=(pow(3,d,M)-1)%M + M*8
    x=top; h=0
    while x%2==0: x//=2; h+=1
    # x odd now (from the low digits); next run length = trailing ones of x
    r=0; y=x
    while y&1 and r<S-h-1: y>>=1; r+=1
    cnt[r]+=1
print("m=1: next run length after the drop, counted over one full period of run lengths d (2^22 values):")
print("  ",sorted((k,v) for k,v in cnt.items() if k<14))
