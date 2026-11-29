"""A certificate for Terras's conjecture (notes section 39).

With the one-digit step (odd x to (3x+1)/2, even x to x/2), run to the balance
point: the first step n with 3^u < 2^n (u odd steps). The Lean claim
terras_certificate says the number is then below x whenever
u * 3^u < 3x (2^n - 3^u). This lists every odd x below LIMIT that the
condition does not certify, and checks that each certified x really is below
its start there.
"""
import sys
LIMIT = int(sys.argv[1]) if len(sys.argv) > 1 else 1_000_000

def syr(x): return (3 * x + 1) // 2 if x % 2 else x // 2

missed = []
for x in range(3, LIMIT, 2):
    v, n, u = x, 0, 0
    while not 3 ** u < 2 ** n:
        if v % 2: u += 1
        v = syr(v); n += 1
    if u * 3 ** u < 3 * x * (2 ** n - 3 ** u):
        assert v < x
    else:
        missed.append((x, u, n, v))
print(f"odd numbers 3 to {LIMIT:,}: {(LIMIT - 3) // 2 + 1:,}; not certified by the condition: {len(missed)}")
for x, u, n, v in missed:
    print(f"  {x}: {u} odd steps of {n}; at the balance point it is {v}, {'below' if v < x else 'NOT below'} its start")
