"""The long paradoxical trips through runs (notes section 54).

Recomputes Rozier and Terracol's paradoxical trips with the one-digit step (odd x to
(3x + 1)/2, even x to x/2): a trip of j steps with q odd steps from n is paradoxical when
3^q < 2^j and the number reached is at least n. Then:
  1. checks the run push law on every run from odd starts below 200,000;
  2. splits every long trip (more than 8 steps) into runs and measures each run's push;
  3. shows the loss from joining a run partway, and the near misses that join late.
Runs in a few seconds.
"""
from fractions import Fraction as F
from math import log
from collections import Counter

T = lambda x: x // 2 if x % 2 == 0 else (3 * x + 1) // 2
def v2(n): return (n & -n).bit_length() - 1
def push(x, i): return log(1 + (1 - (2 / 3) ** i) / x)   # run of i odd steps from odd x

def runs(n, j):
    """Split j steps from n into runs (start, full run length, odd steps used)."""
    out, x, s = [], n, 0
    while s < j:
        if x % 2 == 0:
            x //= 2; s += 1; continue
        d = v2(x + 1); i = min(d, j - s); out.append((x, d, i))
        for _ in range(i): x = T(x)
        s += i
    return out

# 1. The run push law: i odd steps from odd x (x ending in at least i binary 1s) land on
#    (3/2)^i * x * (1 + (1 - (2/3)^i) / x) exactly.
bad = 0
for x in range(1, 200000, 2):
    for i in range(1, v2(x + 1) + 1):
        y = x
        for _ in range(i): y = T(y)
        bad += F(y) != F(3, 2) ** i * x * (1 + (1 - F(2, 3) ** i) / x)
print("run push law, failures:", bad)

# 2. The trips.
trips = []
for n in range(3, 5000):
    x, q = n, 0
    for j in range(1, 93):
        q += x & 1; x = T(x)
        if x <= 2: break
        if 3 ** q < 2 ** j and x >= n: trips.append((n, j, q))
P = [27]
while P[-1] > 2: P.append(T(P[-1]))
S = set(P)
L = [t for t in trips if t[1] > 8]
print(len(trips), "paradoxical trips,", len({t[0] for t in trips}), "starts;", len(L), "with more than 8 steps")
breaks, onpath, enough = Counter(), 0.0, 0
for n, j, q in L:
    need = j * log(2) - q * log(3)
    ps = [(push(x, i), x, d) for x, d, i in runs(n, j)]
    tot = sum(p for p, _, _ in ps)
    assert tot >= need - 1e-12
    on = sum(p for p, x, _ in ps if x in S)
    onpath += on / tot; enough += on >= need
    for p, x, d in ps:
        if tot - p < need: breaks[(x, d)] += 1
print("runs whose removal breaks the most trips (start, length): count", breaks.most_common(5))
print("average share of push from runs on 27's path: %.2f; 27's runs alone enough for %d" % (onpath / len(L), enough))

# 3. Joining a run partway, and the near misses.
for x, d in ((103, 3), (31, 5)):
    y = x
    for i in range(d):
        print(f"run from {x} (length {d}) joined after {i} steps at {y}: push {(1 - (2/3) ** (d - i)) / y:.5f}")
        y = T(y)
for n, j in ((651, 46), (2313, 46), (14879, 65)):
    x = n
    for _ in range(j): x = T(x)
    print(f"near miss: {n} -> {x} after {j} steps")

# 4. Every paradoxical trip of 9 to 92 steps passes through 137, 206, 103, 155, 233.
#    Its smallest odd value m satisfies (1 + 1/(3m))^q >= 2^j / 3^q (each odd step's +1 is
#    worth at most a factor 1 + 1/(3m)), which bounds m for each (j, q); its end lies on m's
#    path and is at least its start, so the start is at most the highest value on the path
#    of some odd m up to that bound.
M = 0
for j in range(9, 93):
    for q in range(1, j):
        if 3 ** q < 2 ** j:
            M = max(M, int(1 / (3 * ((2 ** j / 3 ** q) ** (1 / q) - 1))))
def peak(x):
    top = x
    while x > 2: x = T(x); top = max(top, x)
    return top
B = max(peak(m) for m in range(1, M + 1, 2))
print("smallest odd value at most", M, "; starts at most", B)
core, bad, count = [137, 206, 103, 155, 233], 0, 0
for n in range(3, B + 1):
    x, q, p = n, 0, [n]
    for j in range(1, 93):
        q += x & 1; x = T(x); p.append(x)
        if x <= 2: break
        if j > 8 and 3 ** q < 2 ** j and x >= n:
            count += 1
            bad += not any(p[i:i + 5] == core for i in range(len(p) - 4))
print(count, "trips of 9 to 92 steps from starts up to", B, "; missing the stretch:", bad)
