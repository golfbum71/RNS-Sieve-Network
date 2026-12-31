"""Ladder remainders (notes section 55; Lean `ladder_remainders` in CollatzLaws).

The ladder u, 4u + 1, 16u + 5, ... takes every remainder on division by 3^j exactly once in
any 3^j consecutive rungs. Checked for j up to 7 and many starts; prints the ladder above 7
(9, 37, 149, ...) with its remainders on division by 9. Runs in a few seconds.
"""
bad = 0
for j in range(8):
    M = 3 ** j
    for u in list(range(400)) + [341, 9557, 10 ** 12 + 7]:
        x, seen = u, set()
        for _ in range(M): seen.add(x % M); x = 4 * x + 1
        bad += len(seen) != M
print("failures:", bad)
x, out = 9, []
for _ in range(10): out.append((x, x % 9)); x = 4 * x + 1
print("ladder above 7, with remainders on division by 9:", out)
