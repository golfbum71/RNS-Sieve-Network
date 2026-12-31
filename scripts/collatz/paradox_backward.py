"""Rebuilding the long paradoxical trips backward from 27's path (notes section 54).

Every long paradoxical trip (more than 8 steps) ends on 27's path. Here they are rebuilt
from the path alone: for each point w of 27's path, walk backward through the numbers off
the path that reach w (predecessors of y under the one-digit step: 2y, and (2y - 1)/3 when
that is a whole odd number), and test each start up to 4616 against every later end on
the path. A start up to 4616 never climbs above 4,076,810 before it joins the path (checked
here), so that cap makes the backward walk complete. Also prints how each trip joins the
path (from above, by halving) and the split of each trip into its descent and its ride.
Runs in about a second.
"""
from math import log
from collections import Counter

T = lambda x: x // 2 if x % 2 == 0 else (3 * x + 1) // 2
P = [27]
while P[-1] > 2: P.append(T(P[-1]))
idx = {v: i for i, v in enumerate(P)}; S = set(P)
END = max(P)   # 4616: a paradoxical start is at most its end

cap = 0
for n in range(3, END + 1):
    x = n
    while x not in S and x > 2:
        x = T(x); cap = max(cap, x)
print("highest value before joining 27's path, starts up to", END, ":", cap)

found = []
for w in P:
    st = [(w, 0, 0)]
    while st:
        y, b, a = st.pop()
        preds = [(2 * y, 0)]
        if (2 * y - 1) % 3 == 0 and ((2 * y - 1) // 3) % 2 == 1: preds.append(((2 * y - 1) // 3, 1))
        for u, odd in preds:
            if u in S or u > cap: continue
            st.append((u, b + 1, a + odd))
            if u > END: continue
            j, q = b + 1, a + odd
            for k in range(idx[w], len(P) - 1):
                q += P[k] & 1; j += 1
                if P[k + 1] <= 2: break
                if 3 ** q < 2 ** j and P[k + 1] >= u: found.append((u, j, q, w))
for k0, n in enumerate(P):   # starts on the path itself
    j = q = 0
    for k in range(k0, len(P) - 1):
        q += P[k] & 1; j += 1
        if P[k + 1] <= 2: break
        if 3 ** q < 2 ** j and P[k + 1] >= n: found.append((n, j, q, None))
L = [f for f in found if f[1] > 8]

fw = set()
for n in range(3, 5000):
    x, q = n, 0
    for j in range(1, 93):
        q += x & 1; x = T(x)
        if x <= 2: break
        if 3 ** q < 2 ** j and x >= n and j > 8: fw.add((n, j))
print("backward rebuild:", len(L), "long trips; same set as the forward search:", fw == {(f[0], f[1]) for f in L})

entry = Counter()
for n, j, q, w in L:
    if w is None: entry["starts on the path"] += 1; continue
    x = n
    while T(x) != w: x = T(x)
    entry[f"joins at {w} from {x}"] += 1
print("how the trips join 27's path:", entry.most_common())

rows = []
for n, j, q, w in L:
    if w is None: continue
    x, b, a = n, 0, 0
    while x != w: a += x & 1; x = T(x); b += 1
    drop = b * log(2) - a * log(3); climb = (q - a) * log(3) - (j - b) * log(2)
    rows.append((w, a, b, drop - climb))
print("bare drop of the descent minus bare climb along the path (what the push must cover): %.4f to %.4f"
      % (min(r[3] for r in rows), max(r[3] for r in rows)))
print("distinct (entry, descent) patterns:", len({r[:3] for r in rows}))
