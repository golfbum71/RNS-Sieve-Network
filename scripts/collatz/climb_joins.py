# Part of the CollatzHub notes (docs/COLLATZ_NOTES.md), session of 2026-11-28.
"""Joining a climb on the way up (COLLATZ_NOTES section 53). For every odd x below N that
starts with a climb and is not already on a smaller number's path, finds the first
climb step where a smaller number's path joins, and which ladder number
4^i v + (4^i - 1)/3 brings it in."""
import collections
N=300000
first={}   # value -> smallest starting number whose path contains it
for z in range(1,N):
    v=z
    while v not in first:
        first[v]=z
        v = v//2 if v%2==0 else 3*v+1
def col(v): return v//2 if v%2==0 else 3*v+1
res=collections.Counter(); ex=[]
for x in range(7,N,4):
    if first.get(x,x)<x: continue          # x already on a smaller number's path
    j=0
    while (x+1)>>j&1==0: j+=1
    v=x
    for k in range(1,j):
        v=col(col(v))                       # next climb point v_k
        z=first.get(v)
        joined = z is not None and z<x
        res[(min(k,4),joined)]+=1
        if joined and len(ex)<6: ex.append((x,k,v,z))
print(res); print(ex)
fj=collections.Counter(); via=collections.Counter(); ex2=[]
for x in range(7,N,4):
    if first.get(x,x)<x: continue
    j=0
    while (x+1)>>j&1==0: j+=1
    v=x; pts=[]
    for k in range(1,j):
        w=3*v+1; v=w//2; pts.append((k,w,v))
    for k,w,v in pts:
        if first.get(w,w)<x:
            # where does the smaller number enter: from 2w (above) ?
            fj[k]+=1
            if len(ex2)<4: ex2.append((x,k,w,first[w]))
            break
print("first climb step where a smaller number joins:",sorted(fj.items()))
print(ex2)
viaC=collections.Counter()
for x in range(7,N,4):
    if first.get(x,x)<x: continue
    j=0
    while (x+1)>>j&1==0: j+=1
    v=x
    for k in range(1,j):
        w=3*v+1
        if first.get(w,w)<x:
            z=first[w]; zp=set(); t=z
            while t!=1: zp.add(t); t=t//2 if t%2==0 else 3*t+1
            i=next(i for i in range(1,40) if (4**i*v+(4**i-1)//3) in zp)
            viaC[(k, i)]+=1
            break
        v=w//2
print("join step, ladder number used (i: 4^i v + (4^i-1)/3):",sorted(viaC.items()))
bad=sum(1 for x in range(7,N,4) for _ in [0] if False)
