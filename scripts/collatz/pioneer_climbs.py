"""Pioneer climbs never share a value (COLLATZ_NOTES section 44).

For every pioneer below N (odd, the smallest number whose path tops out at a
given highest odd value, above it), takes its climb from the pioneer up to that
value, checks that no value lies on two climbs, and counts the pioneers whose
descent lands on another pioneer's climb.
"""
col=lambda x: x//2 if x%2==0 else 3*x+1
N=200000
best={}   # highest odd value -> smallest odd start reaching it as its top
climb_of={}
def path(n):
    p=[n]
    while p[-1]!=1: p.append(col(p[-1]))
    return p
pioneers=[]
for n in range(3,N,2):
    p=path(n); P=max(v for v in p if v%2)
    if P>n and P not in best:
        best[P]=n; i=p.index(P); pioneers.append((n,P,p[:i+1]))
owner={}; clash=0; desc_onto=0
for n,P,c in pioneers:
    for v in c:
        if v in owner: clash+=1
        owner[v]=n
print("pioneers below",N,":",len(pioneers))
print("values shared by two pioneers' climbs (pioneer up to its highest odd value):",clash)
# how do pioneer paths meet? descent of one landing on the climb of another
for n,P,c in pioneers[:]:
    p=path(n); i=p.index(P)
    for v in p[i+1:]:
        if v in owner and owner[v]!=n: desc_onto+=1; break
print("pioneers whose descent lands on another pioneer's climb:",desc_onto)
