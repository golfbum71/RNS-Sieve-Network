# Part of the GoldbachStacks notes (docs/GOLDBACH_NOTES.md), session of 2026-12-06.
"""
Goldbach layers: the shift test.

Every row keeps its marks from the real primes: the row whose top is s has
marks at (s + q)/2 for every odd prime q <= s. Only the shifts (the values s at
the tops of the rows) are replaced. A made-up shift
  * stays on the 6n+-1 rails (so the mod-6 hop rules hold),
  * takes a gap size drawn from the real prime gaps,
  * never exceeds the largest real prime gap up to that point (at least 6,
    the smallest limit that always allows a step on the rails).

Part 1: random legal shifts -> which stack counts are left open.
Part 2: shifts chosen on purpose to dodge one target -> which real primes the
        dodge has to leave out.

Usage:  python goldbach_shift_test.py [LIMIT] [RUNS]   (defaults 100000, 5)
Needs numpy.
"""
import sys
import numpy as np


def odd_prime_flags(n):
    s = np.ones(n + 1, dtype=bool)
    s[:2] = False
    s[4::2] = False
    for i in range(3, int(n ** 0.5) + 1, 2):
        if s[i]:
            s[i * i :: 2 * i] = False
    s[2] = False
    return s


def on_rails(x):
    return x % 6 in (1, 5)


def main(limit, runs):
    top = 2 * limit + 10
    isp = odd_prime_flags(top)
    P = np.flatnonzero(isp)
    gaps = np.diff(P[P >= 5]).tolist()

    # cap[x] = largest real prime gap among primes up to x, at least 6
    cap = np.zeros(top + 1, dtype=np.int64)
    cap[P] = np.r_[2, np.maximum.accumulate(np.diff(P))]
    cap = np.maximum.accumulate(cap)
    cap[cap < 6] = 6

    def uncovered(S):
        cov = np.zeros(2 * limit + 1, dtype=bool)
        for v in S:
            if v > 2 * limit:
                break
            q = P[: np.searchsorted(P, v, side="right")]
            t = v + q
            cov[t[t <= 2 * limit]] = True
        N = np.arange(3, limit + 1)
        return N[~cov[2 * N]]

    print(f"real primes as shifts: {len(uncovered(P))} stack counts left open (3 to {limit:,})")

    for seed in range(runs):
        rng = np.random.default_rng(seed)
        S, x = [3, 5], 5
        while x < 2 * limit:
            c = cap[min(x, top)]
            while True:
                g = gaps[rng.integers(len(gaps))]
                if g <= c and on_rails(x + g):
                    break
            x += g
            S.append(x)
        open_ = uncovered(np.array(S))
        print(f"random run {seed}: {len(S):,} shifts, left open: {open_.tolist()[:10]}")

    for target in (1009, 10007, 99991):
        if target > limit:
            continue
        T = 2 * target
        below = P[P < target]
        x = int(below[-1])
        chosen = []
        while x < T - 3:
            nxt = None
            for g in range(2, int(cap[x]) + 1, 2):
                y = x + g
                if on_rails(y) and (y > T - 3 or not isp[T - y] or T - y > y):
                    nxt = y
                    break
            if nxt is None:
                print(f"target {target}: dodge failed")
                break
            chosen.append(nxt)
            x = nxt
        else:
            used = set(chosen)
            left_out = [int(p) for p in P if target <= p <= T - 3 and p not in used]
            print(f"target {target}: dodged; real primes left out of the shifts: "
                  f"{len(left_out)}, first few {left_out[:4]}")


if __name__ == "__main__":
    lim = int(sys.argv[1]) if len(sys.argv) > 1 else 100_000
    rn = int(sys.argv[2]) if len(sys.argv) > 2 else 5
    main(lim, rn)
