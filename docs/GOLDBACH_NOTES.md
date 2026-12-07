# Goldbach layers: the prime pattern and its own shifts — session notes

On 2026-12-04 to 2026-12-06 Goldbach's conjecture was worked through in the
network's 6n±1 terms, starting from Geoffrey Fischer's picture of every number
as stacks of two. This page records what those sessions found: the parts
proved in Lean (the layer section of node
[`GoldbachStacks`](nodes/GoldbachStacks.md)), the parts that follow exactly
from the 6n±1 scaffold but are not yet in Lean, and the parts measured by
computer (with the scripts that reproduce them, in
[`scripts/goldbach/`](../scripts/goldbach/README.md)). Each item is marked:

- **Proved**: a Lean claim of `GoldbachStacks`, built on GitHub with the
  standard axioms only.
- **Exact**: follows directly from the definitions or the 6n±1 scaffold; not
  yet a Lean claim. (The three exact facts first recorded here, the rail rule,
  the reach as a gap sum and the two combs, were proved in Lean on 2026-12-06.)
- **Measured**: a computer count over the stated range; true there, not
  proved beyond it.

Nothing on this page proves Goldbach's conjecture. It is stated in layer form
in `GoldbachStacks` as `layers_cover` and never claimed. Section 6 says what
is open.

## 1. Summary

When random shifts of legal size are laid over the real prime pattern, they
cover every stack count from 105 to 100,000 (**measured**). A gap that is
never covered appears only when the shifts are chosen to step around exactly
the rows that would land. The real primes cannot do that, because their
shifts and their pattern are the same list.

## 2. The layer picture

Every odd prime is stacks of two with a half stack left over: 3 = 1.5
stacks, 5 = 2.5, 7 = 3.5, 11 = 5.5. Two primes added together give a whole
number of stacks, because the halves combine. An even number 2N is N stacks.

The primes arrive in order. When a prime arrives it is added to every prime so
far, itself included, and the stack counts it reaches form its **layer**:

- **Upper wall:** the prime paired with itself, at a stack count equal to the
  prime.
- **Lower wall:** the prime paired with 3, at (prime + 3) ÷ 2.
- **Inside:** the prime paired with each earlier prime, at their sum ÷ 2.

Read from its right end, a layer is the list of earlier primes, reflected and
halved. When the next prime arrives, every mark slides right by half the new
prime gap, and one new mark appears at the top. Each row is the row before
it, slid over, plus one mark; the whole diagram is fixed by the sequence of
prime gaps.

**Goldbach's conjecture in this picture:** every stack count from 3 up is
reached by some layer. A stack count the layers have passed over but not yet
reached is a **gap** in the coverage. Every gap seen so far is closed by a
later layer.

![Layers for the primes 3 to 199](goldbach/layers-funnel.png)

Layers for the primes 3 to 199. Blue line: upper wall. Purple line: lower
wall. Dashed red line: the leftmost gap-filler in each layer (measured). The
bottom row shows the stack counts covered so far; 184 is still open at 199
and is closed by layer 211.

### What is proved in Lean

The node uses heights: the prime 2h + 1 has height h, so every quantity is a
whole number. All of these are **proved** (built 2026-12-04, standard axioms
only):

| Claim | Statement |
|---|---|
| `layer_span` | A layer runs from one above its height to twice its height. |
| `window_has_stack` | Every target has a stack whose layer spans it (Bertrand's postulate, from Mathlib: `Nat.exists_prime_lt_and_le_two_mul`). |
| `layer_shift` | A layer slid over by a difference in height lies inside every later layer. |
| `layer_next` | For two stacks in a row, the later layer is exactly the earlier one slid over, plus one new mark at twice the new height. |
| `layers_cover_iff_no_gap` | Full coverage by the layers is the same as the stacks never leaving a gap. |
| `layers_cover_iff_goldbach` | Full coverage by the layers is the same as Goldbach's conjecture. |

## 3. Gaps, shifts and reach

One sequence, the gaps between primes, decides both the shape of every row and
how long a gap in the coverage waits. A **shift** is the arrival of the next
prime. The **reach** of a fill is how far below the top of its layer the
filling mark sits, in stacks.

### The example of stack count 184

Stack count 184 (2 × 184 = 368) is first passed by layer 191 and first reached
by layer 211:

| Layer | Partner needed (368 − layer) | Result |
|---|---|---|
| 191 | 177 = 3 × 59 | miss |
| 193 | 175 = 5 × 5 × 7 | miss |
| 197 | 171 = 3 × 3 × 19 | miss |
| 199 | 169 = 13 × 13 | miss |
| 211 | 157, prime | lands |

It took 5 shifts. The reach is 211 − 184 = 27 stacks, and it is exactly the
prime gaps added up over those shifts: 7 (184 up to 191) + 2 + 4 + 2 + 12 = 27
(**exact**: reach = the prime gaps summed over the shifts, for every stack
count; **proved** as `reach_is_gap_sum`).

![Stack count 184, step by step](goldbach/reach-184.png)

### The rule that links the two

From any stack count, list the distances up to each prime above it and down to
each prime below it. The number of shifts it needs is how far along the up
list you go before a distance appears that is also in the down list (**exact**).
For 184 the first shared distance is 27 (211 above, 157 below), the 5th entry
of the up list.

The 6n±1 scaffold restricts which distances can match. When the stack count is
not a multiple of 3, only distances that are multiples of 3 can pair; when it
is a multiple of 3, only distances that are not (**exact**; also **measured**
for every stack count up to 1 million, apart from pairs that use the prime 3; **proved** as `distance_rule`, with the rail rule as `rail_rule`).

### How long gaps survive

Counted in shifts, for every stack count up to 20 million (**measured**):

| Stack count | Filled by layer | Shifts |
|---|---|---|
| 184 | 211 | 5 |
| 344 | 419 | 13 |
| 8,504 | 8,837 | 41 |
| 181,267 | 182,353 | 92 |
| 1,159,864 | 1,161,481 | 119 |
| 17,337,839 | 17,340,539 | 164 |

![Shifts each gap survives](goldbach/shifts-equal-log.png)

The longest wait grows far more slowly than the number of primes: from about
41 shifts at 1,000 primes to about 160 at 1 million. From 3 shifts on, each
additional shift closes about 14% of the gaps still open; the share of gaps
surviving each shift edges up slowly from 0.86 to 0.87.

The record reach in stacks rises in the same staircase shape as the largest
prime gap, but it is not equal to it: about 9 times the largest half-gap for
primes up to 1,000, and about 31 times for primes up to 10 million, a multiple
still growing in this range. Since the reach is a sum of gaps over a run of
shifts, its shape follows the gaps.

### Where gaps close

Gaps close only near the upper wall of a layer. As a fraction of the layer's
prime, the deepest fill is at most 0.29 (layer 31), at most 0.095 for primes
above 1,000 and at most 0.0015 for primes above 1 million (**measured**). The
left part of every layer only repeats stack counts already reached.

## 4. One column inside the rows

To see why a row misses, take one stack count and read down its column. Stack
count 1009 is a hard case: 1009 is prime, so no small wheel divides it. Its
even number is 2018. The 137 layers from 1009 to 2011 all pass over column
1009; each needs one partner, 2018 minus its prime, and lands only if that
partner is prime.

| What happens in the row | Rows | Why |
|---|---|---|
| Partner is a multiple of 3 | 68 | Off the 6n±1 rails. For 2018 only layers of the form 6n + 1 can land. |
| Partner caught by the comb of 5, 7, 11 or 13 | 34 | A small wheel divides the partner. |
| Partner is prime × prime, both sides 17 or more | 7 | 361 = 19×19, 391 = 17×23, 529 = 23×23, 589 = 19×31, 697 = 17×41, 817 = 19×43, 901 = 17×53 |
| Partner is prime: the row lands | 28 | Including 1009 + 1009 |

![Column 1009 inside the rows](goldbach/column-1009.png)

Multiples of 3 and the combs of small wheels can be predicted in advance for
any column, from remainders alone. A partner that passes every small comb is
either prime or prime × prime, and nothing in the comb pattern says which.

### The combs

For a fixed even number, each wheel blocks two evenly spaced sets of partners:
the multiples of the wheel counted from 0, and those whose mirror is a multiple
counted back from the even number. When the wheel divides the even number the
two sets coincide and block half as much; otherwise they are offset and block
twice as much (**proved** as `combs_coincide_iff` and `combs_apart`). This is why the hardest stack counts are those with
no small factors, such as primes.

![The combs and what passes them, for 2018](goldbach/combs-2018.png)

The 68 partners tested for 2018 on the 6n±1 rails. The combs of 5, 7, 11 and
13 remove 34 of them exactly; the 34 left are 27 primes (hits) and 7 products
of two primes of 17 or more (misses).

### Prime × prime

For larger stack counts, the products of two large primes catch up with the
primes among the partners that pass the combs (**measured**; a small-side
rectangle has a factor no larger than the fourth root of 2N):

| Stack count | Layers in window | Partner prime | Small-side rectangle | Prime × prime only |
|---|---|---|---|---|
| 1,001 | 134 | 43 | 84 | 8 |
| 10,001 | 1,033 | 176 | 744 | 115 |
| 100,001 | 8,391 | 1,171 | 6,263 | 957 |
| 1,000,001 | 70,435 | 7,332 | 56,545 | 6,559 |
| 1,999,993 | 134,213 | 13,130 | 109,034 | 12,050 |

This balance between primes and products of two primes is the parity problem
of sieve theory, identified by Selberg in 1949. It is why the combs on their
own cannot prove coverage.

## 5. The shift test

The test asks whether the prime pattern in the rows forces coverage even when
the shifts are not the primes. Every row keeps its marks from the real primes;
only each row's shift, the value at its top, is replaced. A made-up shift must
stay on the 6n±1 rails and follow the mod-6 hop rules, use a gap size drawn
from the real prime gaps, and never exceed the largest real prime gap at that
size (or 6 near the start, where no smaller step can stay on the rails). Every
stack count from 3 to 100,000 was checked (**measured**).

### Random legal shifts

| Run | Shifts used | Stack counts left open |
|---|---|---|
| Real primes as shifts | — | none |
| Random run 0 | 17,665 | 6 and 104 |
| Random run 1 | 17,691 | 6 |
| Random run 2 | 17,258 | 6 |
| Random run 3 | 17,635 | 6 |
| Random run 4 | 17,662 | 6 |

Stack count 6 (6 + 6 = 12) can only be reached by 5 + 7, and a random walk
often hops past 7. Past 104, no random run left a stack count open.

### Shifts chosen to dodge one target

An adversary chose legal shifts, step by step, to avoid a single target. It
succeeded every time, but only by leaving out exactly the primes whose partner
is prime: the rows that would have landed.

| Target | Real primes left out of the shifts | First few left out |
|---|---|---|
| 1009 | 28 | 1009, 1021, 1051, 1231 |
| 10007 | 174 | 10007, 10091, 10163, 10181 |
| 99991 | 1,084 | 99991, 100153, 100189, 100411 |

### Reading the test

Legal shift sizes alone do not create gaps that stay open: random ones are
covered by the prime pattern. A permanent gap needs shifts that steer around
particular primes. The real list cannot steer, because its shifts are the same
primes that build the pattern. The protection comes from the list being used
twice, once as the pattern and once as the shifts.

The same point appears with a fixed fake list. Deleting 53, 59, 71, 83, 89 and
97 from the primes keeps every hop on the rails, yet leaves 100 (stack count
50) with no pair, since each of its six pairs (3 + 97, 11 + 89, 17 + 83,
29 + 71, 41 + 59, 47 + 53) loses a member. An argument that uses only hop
sizes or rails would apply to that list too, so it must use something the fake
list breaks: every number inside a prime gap is composite, and every number
that is not composite is in the list.

## 6. What is and isn't shown

| Kind | Statement | Where |
|---|---|---|
| Proved | Layer span, window, shift law, next layer, and coverage equivalent to Goldbach | Lean, `GoldbachStacks` |
| Proved | Rail rule: remainder 1 on division by 3 needs two 6n+1 primes, remainder 2 needs two 6n−1 primes, remainder 0 needs one of each; and the matching distance rule | Lean, `rail_rule`, `distance_rule` (resting on `Wheel6`) |
| Proved | Reach = the prime gaps added up over the shifts | Lean, `reach_is_gap_sum` |
| Proved | A wheel's two combs coincide exactly when it divides the even number, and share no split point otherwise | Lean, `combs_coincide_iff`, `combs_apart` |
| Measured | No gap left open up to 20 million stack counts; longest wait 164 shifts | `goldbach_layers_shifts.py` |
| Measured | Each shift closes about 14% of the gaps still open | `goldbach_layers_shifts.py`, to 20 million |
| Measured | Random legal shifts over the prime pattern leave nothing open past 104 | `goldbach_shift_test.py`, five runs to 100,000 |
| Open | Why the primes' own gaps never build rows that leave a stack count open forever | Equivalent to Goldbach's conjecture (`layers_cover`) |

Limits of the tests:

- Random runs that cover everything do not show that every legal shift
  sequence does; the dodge shows that some legal sequences leave a gap open.
- Patterns measured up to 20 million do not rule out an exception further out.
  Goldbach's conjecture itself has been checked by computer for every even
  number up to 4 × 10^18.
- The ratios and rates above (about 14% per shift, about 31 half-gaps of
  reach) describe the data in range. They are not derived rules.
- Sieve arguments that use only remainders, such as the combs, cannot separate
  primes from products of two large primes. That is a proved limit of the
  method, the parity problem, not a sign that coverage fails.

## 7. References and related work

The layer picture, the shift test and the dodge test are original to this
project. The sources below are where the same quantities appear under other
names, and where the outside results used here come from.

- [Bertrand's postulate](https://en.wikipedia.org/wiki/Bertrand%27s_postulate), proved in Mathlib as `Nat.exists_prime_lt_and_le_two_mul`: used for `window_has_stack`.
- [OEIS A082467](https://oeis.org/A082467): least k with n − k and n + k both prime; the reach of the first layer to fill stack count n. Its existence for every n ≥ 4 is equivalent to the strong Goldbach conjecture.
- [OEIS A325142](https://oeis.org/A325142): the centered Goldbach partition, the same pair from the other side.
- [OEIS A354836](https://oeis.org/A354836): a triangle of the larger prime in each Goldbach partition, an indexed form of the layer triangle.
- [OEIS A047949](https://oeis.org/A047949): the widest partition; its records come from pairs with 3, the lower wall of the layers.
- [Additive structure of Z(·) mod m_k and Goldbach (arXiv math/0103091)](https://arxiv.org/abs/math/0103091): prime pair sums built from interlacing translates by multiples of 6, organised by the primorial; the closest earlier construction to the layer picture.
- [Oliveira e Silva, Herzog and Pardi, Empirical verification of the even Goldbach conjecture and computation of prime gaps up to 4·10^18, Mathematics of Computation 83 (2014)](https://www.ams.org/journals/mcom/2014-83-288/S0025-5718-2013-02787-1): the computer check of Goldbach to 4 × 10^18.
- [Parity problem (sieve theory)](https://en.wikipedia.org/wiki/Parity_problem): Selberg's 1949 limit on sieves.
- [D.H.J. Polymath, Variants of the Selberg sieve, and bounded intervals containing many primes (arXiv 1407.4897), section 8](https://arxiv.org/abs/1407.4897): a worked account of the parity barrier for modern sieves.
