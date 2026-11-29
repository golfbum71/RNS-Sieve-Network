"""Bridge out: backward branching cannot force a meeting (COLLATZ_NOTES section 43).

Treats 27's Collatz path, from 27 up to 9,232 and down to 46 (96 values), as a
pretend runaway, never using its next step 46 -> 23. Counts the numbers up to
a million whose path joins that stretch (the pretend runaway's tree) and those
that reach 1 without touching it, and checks that no number is in both.
"""
import sys
sys.setrecursionlimit(10000)
col=lambda x: x//2 if x%2==0 else 3*x+1
# 27's path up to (not including) its first value below 27: the pretend runaway segment
S=[27]
while True:
    y=col(S[-1])
    if y<27: break
    S.append(y)
Sset=set(S)
print("segment from 27 to the step before it drops:",len(S),"values, last",S[-1],"-> next",col(S[-1]))
B=10**6
memo={}
def hits(n):
    path=[]
    x=n
    while x not in memo and x!=1:
        if x in Sset: res=True; break
        path.append(x); x=col(x)
    else:
        res = memo.get(x, False)
    for p in path: memo[p]=res
    return res
R=[n for n in range(1,B+1) if hits(n)]
hubs=[n for n in R if n%6==4]
print(f"numbers up to {B} whose path joins the segment (pretend runaway tree): {len(R)} ({100*len(R)/B:.1f}%)")
print(f"  of them hub values 6n-2: {len(hubs)}; smallest members: {R[:12]}")
print(f"numbers up to {B} that reach 1 without touching the segment: {B-len(R)}")
# which hub values on the segment carry branching (have an odd predecessor)
segh=[v for v in S if v%6==4]
print("hub values on the segment:",len(segh),"of",len(S))
# backward from segment hubs: every predecessor's path joins the segment by construction; any member of R reaching 1 by another route?
print("members of the pretend tree whose path avoids the segment:",sum(1 for n in R if not hits(n)))
print("first value after the segment, 23: in the pretend tree?", hits(23))
