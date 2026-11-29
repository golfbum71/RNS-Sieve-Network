"""Working backward from the tide (COLLATZ_NOTES section 41).

The tide of an odd start n is the first value below n under the one-digit step
(odd x to (3x+1)/2, even x to x/2). Every odd start of a tide L lies between L
and 2L, so listing odd starts up to 2M gives every odd start of every tide up
to M. The script then:

  * splits tides by remainder on division by 3 (0: none; 1: always, from 4 on,
    via the start (4L - 1)/3; 2: some);
  * enumerates every first-drop step pattern (coefficient sense) with up to U
    odd steps, computes the class modulo 3^u its tides fill, and reports which
    odd-step counts u add classes not inside an earlier one, against the jump
    of floor(u log2 3).

Usage: python3 tides_backward.py [M] [U]   (defaults 1000000, 14)
"""
import math
import sys
from collections import Counter


def first_drop(n):
    x, u, k = n, 0, 0
    while True:
        if x % 2:
            x, u = (3 * x + 1) // 2, u + 1
        else:
            x //= 2
        k += 1
        if x < n:
            return x, u, k


def patterns(U):
    """Every first coefficient drop with at most U odd steps: (u, k, h, offset),
    where 2^k * tide = 3^u * start + offset and h counts the halvings after the
    last odd step."""
    out = []

    def dfs(k, u, off, h):
        if u > U:
            return
        if 3 ** u < 2 ** (k + 1):
            out.append((u, k + 1, h + 1, off))
        else:
            dfs(k + 1, u, off, h + 1)
        dfs(k + 1, u + 1, 3 * off + 2 ** k, 0)

    dfs(0, 0, 0, 0)
    return out


def main():
    M = int(sys.argv[1]) if len(sys.argv) > 1 else 1_000_000
    U = int(sys.argv[2]) if len(sys.argv) > 2 else 14
    starts = Counter()
    for n in range(3, 2 * M + 1, 2):
        starts[first_drop(n)[0]] += 1
    for r in range(3):
        L_all = [L for L in range(4, M + 1) if L % 3 == r]
        hit = sum(starts[L] > 0 for L in L_all)
        print(f"tides 4..{M} with remainder {r} on division by 3: "
              f"{hit} of {len(L_all)} have an odd start")
    print("remainder 1 always via (4L - 1)/3:",
          all(first_drop((4 * L - 1) // 3)[0] == L for L in range(4, M + 1, 3)))

    kept, new = [], Counter()
    two = []
    for u, k, h, off in patterns(U):
        if u == 0:
            continue
        m = 3 ** u
        L = off * pow(2, -k, m) % m
        if L % 3 == 2:
            two.append((u, k, h, L))
    for u, k, h, L in sorted(two):
        if any(L % 3 ** u2 == L2 for u2, L2 in kept if u2 < u):
            continue
        kept.append((u, L))
        new[u] += 1
    jump = {u: math.floor(u * math.log2(3)) - math.floor((u - 1) * math.log2(3))
            for u in range(2, U + 1)}
    print(f"remainder-2 tide classes, new ones by odd-step count u (u <= {U}):",
          sorted(new.items()))
    print("u adding new classes:", sorted(new), " u where floor(u log2 3) jumps by 2:",
          [u for u in jump if jump[u] == 2])
    print("halvings after the last odd step, over all remainder-2 patterns:",
          sorted(Counter(h for _, _, h, _ in two).items()))


if __name__ == "__main__":
    main()
