"""Pinned stretches (COLLATZ_NOTES section 49): stretches of consecutive pinned run links
along paths from odd starts below 1,000,000, and the biggest rises inside them.
"""
# Stretches of consecutive pinned links along paths. Link i (run d_i, cofactor m_i, drop h_i) is pinned
# when m_i < 2^(h_i + d_{i+1}) * 3^(d_{i-1}): then m_i is fixed by the run numbers around it.
import math
from collections import Counter
def v2(n):
    k=0
    while n%2==0: n//=2; k+=1
    return k
def chain(x):
    out=[]
    while x!=1:
        d=v2(x+1); m=(x+1)>>d; top=3**d*m-1; h=v2(top); out.append((x,d,m,h)); x=top>>h
    return out
seen=set(); best=[]; lens=Counter(); growth=Counter()
for n in range(3,1000000,2):
    R=chain(n)
    run=[]
    for i in range(1,len(R)-1):
        x,d,m,h=R[i]; dp=R[i-1][1]; d2=R[i+1][1]
        if m < 2**(h+d2)*3**dp: run.append(i)
        else:
            if run: 
                key=(R[run[0]][0],len(run))
                if key not in seen:
                    seen.add(key); lens[len(run)]+=1
                    xs=[R[j][0] for j in run]+[R[run[-1]+1][0]]
                    g = max(xs)/xs[0]
                    growth['rises' if max(xs)>xs[0] else 'never above its first']+=1
                    best.append((len(run),xs[0],max(xs)))
            run=[]
best.sort(reverse=True)
print("distinct pinned stretches by length (links):",sorted(lens.items())[-12:])
print("stretches whose numbers rise above their first value:",dict(growth))
print("longest stretches (links, first value, highest value):",best[:8])
rise=[(round(hi/first,2),L,first,hi) for L,first,hi in best if hi>first]
rise.sort(reverse=True)
print("biggest rises inside a pinned stretch (ratio, links, first, highest):",rise[:8])
