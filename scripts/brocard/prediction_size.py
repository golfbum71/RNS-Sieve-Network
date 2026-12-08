"""Size of the BrocardPrediction twin prediction (numerical checks, not proofs).

Part 1: for every twin window with base prime p from 5 to LIMIT, compute the
twin prediction (window length L = 4p + 4):
    L/3 * (prime reciprocals above p up to L + Moebius sum on the 6n±1 tracks up to L) - 1
and its ratio to p / log p.

Part 2: the explicit lower bound from two outside estimates, at sample sizes:
  * Rosser-Schoenfeld (1962) Theorem 5, taken here as
      log log x + B - 1/(2 log^2 x) < sum_{r <= x} 1/r < log log x + B + 1/log^2 x
    (constants and ranges to be checked against the paper before use);
  * Ramare's bound on the ordinary Moebius sum, taken here as
      |sum_{n <= y} mu(n)/n| <= 0.03 / log y for y >= 11815, and <= 1 always
    (constant and range quoted from memory, to be checked against the source).
The track sum is rewritten exactly as sum over k = 2^a 3^b of M(L/k)/k, where M
is the ordinary Moebius sum; this identity is what makes the route work.

Run: python3 scripts/brocard/prediction_size.py
"""
import math

LIMIT = 200000


def part1():
    N = 4 * LIMIT + 8
    mu = [1] * (N + 1)
    isp = [True] * (N + 1)
    isp[0] = isp[1] = False
    for i in range(2, N + 1):
        if isp[i]:
            for j in range(2 * i, N + 1, i):
                isp[j] = False
            for j in range(i, N + 1, i):
                mu[j] *= -1
            for j in range(i * i, N + 1, i * i):
                mu[j] = 0
    m6 = [0.0] * (N + 1)
    recip = [0.0] * (N + 1)
    for n in range(1, N + 1):
        m6[n] = m6[n - 1] + (mu[n] / n if n % 2 and n % 3 else 0)
        recip[n] = recip[n - 1] + (1 / n if isp[n] else 0)
    worst = None
    for p in range(5, LIMIT + 1):
        if not isp[p]:
            continue
        L = 4 * p + 4
        pred = L / 3 * (recip[L] - recip[p] + m6[L]) - 1
        ratio = pred / (p / math.log(p))
        if worst is None or ratio < worst[0]:
            worst = (ratio, p)
    print(f"lowest prediction / (p/log p) for 5 <= p <= {LIMIT}: {worst[0]:.4f} at p = {worst[1]}")
    print("largest |track Moebius sum| * log x for 100 <= x <= N:",
          round(max(abs(m6[x]) * math.log(x) for x in range(100, N + 1)), 4))


def smooth(lim):
    out, a = [], 1
    while a <= lim:
        b = a
        while b <= lim:
            out.append(b)
            b *= 3
        a *= 2
    return out


def track_moebius_bound(L, c=0.03, y0=11815):
    return sum((c / math.log(L / k) if L / k >= y0 else 1) / k for k in smooth(L))


def rs_lower(p, L):
    ll = lambda x: math.log(math.log(x))
    return ll(L) - ll(p) - 1 / (2 * math.log(L) ** 2) - 1 / math.log(p) ** 2


def part2():
    for e in range(4, 21, 2):
        p = 10 ** e
        L = 4 * p + 4
        b = L / 3 * (rs_lower(p, L) - track_moebius_bound(L)) - 1
        print(f"p = 1e{e}: explicit lower bound / (p/log p) = {b / (p / math.log(p)):.3f}")


if __name__ == "__main__":
    part1()
    part2()
