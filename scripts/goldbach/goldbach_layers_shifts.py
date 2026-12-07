# Part of the GoldbachStacks notes (docs/GOLDBACH_NOTES.md), session of 2026-12-06.
"""
Goldbach layers: reach and shifts for every stack count.

Layer picture: the prime p is p/2 stacks. When p arrives, its layer holds the
stack counts (p + q)/2 for every odd prime q <= p. A stack count N is first
reached by the layer N + k, where k is the smallest number with N - k and
N + k both prime (OEIS A082467).

For each stack count N this script computes
  reach  k       = how far below the top of the filling layer N sits (stacks)
  shifts         = number of primes in (N, N + k]: layers that arrived,
                   counting the one that lands
and prints the records, and how many stack counts needed each number of shifts.

Usage:  python goldbach_layers_shifts.py [LIMIT]     (default 2,000,000)
Needs numpy. Memory grows with LIMIT (about 100 MB per 10 million).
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


def main(limit):
    isp = odd_prime_flags(2 * limit + 2)
    primes = np.flatnonzero(isp)
    N = np.arange(3, limit + 1, dtype=np.int64)

    # smallest k with N-k and N+k both odd primes (search outward from the middle)
    k = np.full(N.size, -1, dtype=np.int64)
    todo = np.arange(N.size)
    kk = 0
    while todo.size:
        n = N[todo]
        ok = (n - kk >= 3) & isp[n - kk] & isp[n + kk]
        k[todo[ok]] = kk
        todo = todo[~ok]
        kk += 1

    layer = N + k
    shifts = np.searchsorted(primes, layer, side="right") - np.searchsorted(primes, N, side="right")

    print(f"stack counts 3 to {limit:,}: every one reached (largest reach {k.max()} stacks)")
    print("\nrecords: stack count, filled by layer, shifts, reach")
    order = np.argsort(layer, kind="stable")
    best = -1
    for i in order:
        if shifts[i] > best:
            best = shifts[i]
            print(f"  {N[i]:>12,}  layer {layer[i]:>12,}  {shifts[i]:>4} shifts  reach {k[i]}")

    counts = np.bincount(shifts)
    print("\nshifts needed : stack counts (ratio to the row before)")
    for s in range(1, min(len(counts), 16)):
        r = counts[s] / counts[s - 1] if s > 1 and counts[s - 1] else float("nan")
        print(f"  {s:>3} : {counts[s]:>10,}   {r:.3f}")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 2_000_000)
