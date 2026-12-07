# Goldbach layer scripts (GoldbachStacks notes)

Python 3 with numpy. Run each from this folder, for example
`python3 goldbach_shift_test.py`. They reproduce the measured results recorded in
[`docs/GOLDBACH_NOTES.md`](../../docs/GOLDBACH_NOTES.md); the proved results are
in the Lean node [`GoldbachStacks`](../../docs/nodes/GoldbachStacks.md).

Both work in stack units: the odd prime p is p/2 stacks, and the even number 2N
is N stacks.

| Script | What it reproduces | Notes section | Time |
|---|---|---|---|
| `goldbach_layers_shifts.py [LIMIT]` | For every stack count up to LIMIT: the reach and the number of shifts until a layer lands on it; the records; how many stack counts needed each number of shifts | 3 | about 10 s at 2 million, about 1 min at 20 million |
| `goldbach_shift_test.py [LIMIT] [RUNS]` | The shift test: the real prime pattern with random legal shifts, then shifts chosen to dodge one target | 5 | a few minutes at 100,000 |

Memory grows with LIMIT, about 100 MB per 10 million stack counts.
