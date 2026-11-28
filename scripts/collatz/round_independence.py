"""Do consecutive rounds stay up together more or less than chance (notes
section 37)? For each number that survives its own length, checks whether the
number its round lands on also survives its own length, against the share of
survivors at that length."""
import collections
def T(x): return (3*x+1)//2 if x%2 else x//2
# survivors by level with state (r, L=value after n steps, u)
surv=[(1,2,1)]; S={1:set([1])}; ent={}
counts={}
for n in range(1,23):
    counts[n]=len(surv)
    ent[n]=[(r,L) for r,L,u in surv if r.bit_length()==n and r>1]
    S[n]=set(r for r,_,_ in surv)
    nxt=[]
    for r,L,u in surv:
        for b in (0,1):
            L2=L+3**u*b; u2=u
            if L2%2: u2+=1; L3=(3*L2+1)//2
            else: L3=L2//2
            if 3**u2>2**(n+1): nxt.append((r+b*2**n,L3,u2))
    surv=nxt
counts[23]=len(surv); S[23]=set(r for r,_,_ in surv)
print("level  self-survivors  image is a self-survivor too  expected if independent  ratio")
for n in range(6,21):
    E=ent[n]; hit=0; exp=0.0; tot=0
    for r,L in E:
        y2=L; b2=y2.bit_length()
        if b2>23: continue
        tot+=1
        # image y2 is a self-survivor at its own length: its own ending of b2 digits (= y2) survives b2 steps
        if y2 in S[b2]: hit+=1
        exp+=counts[b2]/2**b2          # chance a random b2-digit ending survives b2 levels
    if tot: print(f"2^{n:<3} {tot:12}  {hit:14}  {exp:20.1f}  {hit/exp:6.2f}")
