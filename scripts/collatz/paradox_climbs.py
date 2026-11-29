"""Paradoxical sequences and the two climbs (COLLATZ_NOTES section 40).

With the one-digit step (odd x to (3x+1)/2, even x to x/2), a trip of j steps
from n with q odd steps is paradoxical (Rozier and Terracol) when 3^q < 2^j and
yet the number reached is at least n. This script lists every paradoxical trip
from a start 3..LIMIT (default 4614), then checks:

  * the counts (593 trips, 550 starts) and the seven (j, q) pairs;
  * the starts by remainder on division by 6 and 24;
  * the ends by remainder on division by 3;
  * the two climbs: every trip of 27 or more steps runs through
    137, 206, 103, 155, 233 on the path of 27 and ends on that path, and every
    shorter trip runs through 11, 17, 26 on the path of 7;
  * the bad-loop runs on the path of 27, in hub indices (odd x has hub index
    (x + 1)/2);
  * the finite-block law (Lean `paradox_block`) for each trip's ending.

Usage: python3 paradox_climbs.py [LIMIT]
"""
import sys
from collections import Counter


def step(x):
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2


def path(n, j):
    s = [n]
    for _ in range(j):
        s.append(step(s[-1]))
    return s


def to_one(n):
    s = [n]
    while s[-1] != 1:
        s.append(step(s[-1]))
    return s


def paradoxical(limit):
    out = []
    for n in range(3, limit + 1):
        x, q, j = n, 0, 0
        while j == 0 or x not in (1, 2):
            q += x % 2
            x = step(x)
            j += 1
            if 3 ** q < 2 ** j and x >= n:
                out.append((n, j, q, x))
    return out


def main():
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 4614
    trips = paradoxical(limit)
    print(f"paradoxical trips from starts 3..{limit}: {len(trips)}, "
          f"distinct starts: {len({t[0] for t in trips})}")
    print("(j, q) pairs:", sorted(Counter((t[1], t[2]) for t in trips).items()))
    starts = [t[0] for t in trips]
    print("starts mod 6:", sorted(Counter(n % 6 for n in starts).items()))
    print("start classes mod 24 used:", len({n % 24 for n in starts}), "of 24")
    print("ends mod 3:", sorted(Counter(t[3] % 3 for t in trips).items()))

    p27, p7 = to_one(27), to_one(7)
    long_ = [t for t in trips if t[1] >= 27]
    short = [t for t in trips if t[1] < 27]
    core27, core7 = {137, 206, 103, 155, 233}, {11, 17, 26}
    print(f"long trips through 137, 206, 103, 155, 233: "
          f"{sum(core27 <= set(path(n, j)) for n, j, _, _ in long_)} of {len(long_)}")
    print(f"long trips ending on the path of 27: "
          f"{sum(e in p27 for *_, e in long_)} of {len(long_)}; "
          f"top of that path: {max(p27)}; largest start: {max(starts)}")
    print(f"short trips through 11, 17, 26: "
          f"{sum(core7 <= set(path(n, j)) for n, j, _, _ in short)} of {len(short)}")

    hub = [(x + 1) // 2 for x in p27 if x % 2]
    runs, k, start = [], 0, None
    for h in hub:
        if h % 2 == 0:
            if k == 0:
                start = h
            k += 1
        else:
            if k:
                m = start >> k
                runs.append(f"2^{k}*{m} -> 3^{k}*{m}")
            k = 0
    print("bad-loop runs on the path of 27 (hub indices):", ", ".join(runs))

    ok = True
    for n, j, q, e in trips:
        r = n % 2 ** j
        land = path(r, j)[-1]
        gap = 2 ** j - 3 ** q
        for t in range(0, 4):
            m = r + 2 ** j * t
            lhs = m <= path(m, j)[-1]
            rhs = r + gap * t <= land
            ok &= lhs == rhs
    print("finite-block law holds on every trip's class (first 4 members):", ok)


if __name__ == "__main__":
    main()
