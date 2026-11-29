"""Sliver numbers and their tides (COLLATZ_NOTES section 42).

For each odd start n below N, with k one-digit steps and u odd steps to its tide
L (the first value below n), checks:

  * the same-quotient law: floor(n / 2^k) == floor(L / 3^u);
  * its proof by the negative member n mod 2^k - 2^k of the same class, which
    takes the same k steps and lands on (L mod 3^u) - 3^u, below 0;
  * hence: n < 2^k (still up after reading all its own digits, the sliver)
    exactly when L < 3^u.

Usage: python3 sliver_tides.py [N]   (default 3000000)
"""
import sys
from collections import Counter


def step(x):
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2  # floor division: right on negatives


def first_drop(n):
    x, u, k = n, 0, 0
    while True:
        if x % 2:
            u += 1
        x = step(x)
        k += 1
        if x < n:
            return x, u, k


def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 3_000_000
    bad = 0
    neg_ok = True
    kinds = Counter()
    for n in range(3, N, 2):
        L, u, k = first_drop(n)
        bad += n // 2 ** k != L // 3 ** u
        y = n % 2 ** k - 2 ** k
        for _ in range(k):
            y = step(y)
        neg_ok &= y == L % 3 ** u - 3 ** u and y < 0
        kinds[(n < 2 ** k, L < 3 ** u)] += 1
    print(f"odd starts below {N} breaking the same-quotient law: {bad}")
    print("negative member lands on (L mod 3^u) - 3^u < 0 every time:", neg_ok)
    print("(start < 2^k, tide < 3^u) counts:", dict(kinds))


if __name__ == "__main__":
    main()
