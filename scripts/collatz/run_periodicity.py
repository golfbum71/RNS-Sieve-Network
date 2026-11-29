"""What follows a run is periodic in the run length (COLLATZ_NOTES section 49).
"""
# Exact version: if the K links after the run use T one-digit steps in all (drops and runs),
# then every run length d2 = d (mod 2^T) followed by the same m gives the same K links.
def v2(n):
    k=0
    while n%2==0: n//=2; k+=1
    return k
def follow(x,K):
    links=[]; steps=0
    d=v2(x+1); m=(x+1)>>d; top=3**d*m-1; h=v2(top); links.append(('drop',h)); steps+=h; x=top>>h
    for _ in range(K):
        if x==1: return None,None
        d=v2(x+1); m=(x+1)>>d; top=3**d*m-1; h=v2(top); links.append((d,h)); steps+=d+h; x=top>>h
    return tuple(links),steps
bad=0; checks=0; maxsteps=0
for m in (1,5,7,11,13,17):
    for K in (1,2,3):
        for d in range(3,120):
            S,T=follow(2**d*m-1,K)
            if S is None: continue
            if T>13: continue
            maxsteps=max(maxsteps,T)
            for j in (1,2,3):
                S2,_=follow(2**(d+j*2**(T-1))*m-1,K)
                checks+=1; bad += S2!=S
print("checks:",checks," failures:",bad,"  (largest period tested 2^%d)"%maxsteps)
# where do long follow-up runs come from? for m = 1, the run lengths d (mod 64) whose next run is 6 or more
long_d=[d for d in range(3,300) if follow(2**d-1,1)[0] and follow(2**d-1,1)[0][1][0]>=6]
print("for 2^d - 1: run lengths d below 300 whose next run is at least 6:",long_d[:20])
print("  their residues mod 64:",sorted({d%64 for d in long_d}))
