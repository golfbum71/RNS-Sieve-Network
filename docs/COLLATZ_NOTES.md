# The Collatz map from the 6n−2 hub — session notes

On 2026-11-24 the Collatz (3x+1) problem was worked through in the network's
6n±1 terms, starting from Geoffrey Fischer's own diagram of the map on the
residues 6n, 6n±1, 6n±2 and 6n+3. This page records everything that session
found: the parts now proved in Lean (node
[`CollatzHub`](nodes/CollatzHub.md)), the parts measured by computer (with the
script that reproduces each number, in
[`scripts/collatz/`](../scripts/collatz/README.md)), and the parts that are
heuristic. Each item is marked:

- **Proved**: a Lean claim of `CollatzHub`, built on GitHub with the standard
  axioms only.
- **Measured**: a computer count over the stated range; true there, not proved
  beyond it.
- **Heuristic**: an argument from averages; it explains the measurements but
  is not a proof.

Nothing on this page proves the Collatz conjecture. It is stated in hub form
in `CollatzHub` as `collatz_hub_form` and never claimed. Section 13 says
exactly where the open part sits.

## 1. The diagram

Geo's diagram follows a number through its residue on division by 6, with the
parity of n deciding each arrow. Green boxes are even (the map halves them),
red boxes are odd (the map sends x to 3x + 1). Checked arrow by arrow, every
arrow is right except one pair: **the two labels leaving 6n+2 are swapped.**
6n+2 halves to 3n+1, which is 6n+1 when n is even (example: 14 → 7) and goes
back to 6n−2 when n is odd (example: 8 → 4). With the labels corrected, the
4-2-1 cycle runs through the diagram as it should (4 is 6n−2 with n = 1,
2 is 6n+2 with n = 0, 1 is 6n+1 with n = 0).

What the diagram shows (all **Proved** as stated in section 2, or immediate):

- Multiples of 3 can only appear at the start of a path: 3x + 1 is never
  divisible by 3, and halving never creates a factor of 3.
- Every odd step lands on 6n−2. This is the **hub**.
- After the first few steps every odd number is 6n−1 or 6n+1, the two columns
  of the network's wheel.

## 2. The hub map and its three loops

Follow the map from the hub value 6n−2 until it returns to the hub. There are
three loops, chosen by the index n:

| Index n | Loop | Next index | Size change |
|---|---|---|---|
| even | through the 6n−1 column (the **bad loop**) | 3n/2 | times 1.5 |
| remainder 1 on division by 4 | through 6n+2 and 6n+1 | (3n + 1)/4 | about times 0.75 |
| remainder 3 on division by 4 | through 6n+2 straight back | (n + 1)/4 | about times 0.25 |

The odd Collatz number feeding hub index n is 2n − 1 (index 14 is 27,
index 16 is 31). The 4-2-1 cycle is the fixed point n = 1. In hub form the
conjecture says every index reaches 1.

**Proved** (`hub_step_tracks_collatz`): the three loops are exactly the
Collatz map, two or three Collatz steps per loop.

## 3. Runs and exits

- **Run formula — Proved** (`run_formula`). A run of bad loops starting from
  an index with k factors of 2 (2^k times an odd number m) lasts exactly k
  loops and ends at 3^k·m. So a single run multiplies the index by (3/2)^k,
  and since k is at most the number of bits of the index, one run can raise
  an index to at most about its 1.585 power.
- **Only the bad loop climbs — Proved** (`up_only_on_bad_loop`). Every peak is
  the end of a run, an odd multiple of 3.
- **The exit — Measured, exact rule checked** (`exit_table.py`). The run's end
  3^k·m is odd, so a drop always follows. It is the times-0.75 drop when 3^k·m
  leaves remainder 1 on division by 4 (k even and m remainder 1, or k odd and
  m remainder 3), and the times-0.25 drop otherwise. The exit's remainder on
  division by 16 decides what follows the drop:

  | Exit mod 16 | Drop | Then |
  |---|---|---|
  | 1 | times 0.75 | another times-0.75 drop |
  | 5 | times 0.75 | a run of 2 or more |
  | 9 | times 0.75 | a times-0.25 drop |
  | 13 | times 0.75 | a run of exactly 1 |
  | 3 | times 0.25 | a times-0.75 drop |
  | 7 | times 0.25 | a run of exactly 1 |
  | 11 | times 0.25 | a times-0.25 drop |
  | 15 | times 0.25 | a run of 2 or more |

  Exits of every length land in every row, so a long run does not push its
  exit toward a better or worse row.
- **Exit pairing — Proved** (`exit_pairing`). An even index and its double
  exit their runs one factor of 3 apart, so one exit takes each drop. When the
  smaller one takes the times-0.75 drop, both land on the same index one loop
  after their runs end. Along a doubling chain the pairs alternate, so every
  even index merges with its half or its double. Example: indices 16 (from 31)
  and 32 (from 63) both land on 61 (Collatz value 364). Only the merge with the
  half settles anything: merging with the double ties an index to a larger
  number, which says nothing (see the soundness test in section 4).
- **The pair is built into the ladder — Proved** (`pairing_is_ladder`). If a
  ladder rung leaving remainder 1 on division by 3 opens a branch entry x, the
  next rung up is divisible by 3 and opens the run entry 2x. The pair (x, 2x)
  is forced by the ladder's cycle through the remainders on division by 3.

## 4. The linking sieve (forward from each residue class)

**The soundness test for every rule.** A rule may settle a number only by tying the number's own forward path to a smaller number: the path drops below the start, or it runs into the path of a smaller number. Being reached from a larger number settles nothing; in particular "every number is the half of its double, so it came from a halving" proves nothing, because it is a fact about the double, and an odd number's own next step is 3n + 1, upward. Every rule in this sieve (dropping below the start, entry from two thirds of itself, merging with the half at a run exit, coalescence with a smaller start) passes this test; the code checks "smaller than the start" each time.

`collatz_link_sieve.py` follows whole residue classes of the index forward
until every member provably drops below its start, or the known bits run out
(an **open** class, a problem area). Linking rules close more classes. At
depth 20 (classes modulo 3 times 2^20), **Measured**:

| Rules on | Open classes | Open share |
|---|---|---|
| residues only, modulo 2^20 | 42,318 | 4.04% |
| plus the mod-3 rule (a multiple of 3 is entered from two thirds of itself; **Proved** as `run_entry`) | 84,636 of 3·2^20 | 2.69% |
| plus coalescence with a smaller number's path | 84,256 | 2.68% |
| plus exit pairing at the start | 71,178 | 2.26% |
| plus exit pairing at every run exit along the path | 59,334 | 1.89% |

The open share keeps shrinking and never reaches zero. The open classes are
mostly short runs followed by the times-0.75 drop, chained. Coalescence closes
little because two of the three backward links lead to larger numbers
(**Proved**: `predecessors_complete`), so merging usually joins a larger path.

**Measured** (`glide_bits.py`): climbs last far longer than the starting bits
can dictate. The climb of 27 (index 14) uses 58 bits of loop decisions against
under 4 bits in its start, so later loops are decided by bits that the
multiplications by 3 create.

## 5. Chunks built backward, and meeting in the middle

- **The ladder — Proved** (`ladder_entry`, `ladder_cycle`, `rung_hub_value`).
  Every index v is entered from 4v − 1, whose hub value is 4 times that of v;
  rung i has hub value 4^i times. Rungs step down by one remainder on division
  by 3 each time, so within any three rungs there is a run entry and a branch
  entry.
- **Ladder chunks — Measured** (`ladder_chunks.py`). Growing chunks backward
  from 1, generation by generation, covers half of all indices up to 4,096 by
  generation 25, up to 16,384 by 30, up to 65,536 by 35, and up to 262,144 by
  40: about five generations for each fourfold range. 90% takes 54, 59, 66
  and 71 generations.
- **Meeting in the middle — Measured** (`meet_middle.py`). For the 2,761
  problem-area indices up to 65,536, chunks grown to generation 60 cover 85% of
  the range, the average problem index meets a chunk within 6 loops, and the
  worst total cost (generations plus loops) is lowest there: 140, against 155
  forward only and 257 backward only. Checking exit pairing and run walk-backs
  at the climbers' peaks added nothing; chunk membership already contains the
  whole path below the cap, so the climbers are limited only by their peaks.
- **Doubling chains do not close up — Measured** (`doubling_chain.py`). The
  pair merge points of one chain (m, 2m, 4m, ...) follow w → 9w − 2, but
  neighboring pairs meet only after 8 to 95 loops with no bound, so pairing
  stays local.

## 6. Climbers, peaks and mountains

- **Who climbs — Measured** (`climber_profile.py`, the 2,000 highest climbers
  among indices 1,024 to 2^20): 58% have an index divisible by 4 (25%
  overall), 34% divisible by 16 (6% overall), only 5% leave remainder 3 on
  division by 4 (25% overall), with no bias on division by 3. In ordinary
  Collatz terms: odd numbers ending in many 1 bits. 91% of their peaks are
  divisible by 9 (52% overall) and 33% are reached by runs of 6 or more (6%
  overall). They peak about a third of the way along their path (8% overall).
- **Shared peaks — Measured.** Those 2,000 climbers have only 373 distinct
  peaks; the most shared peak (index 413,685,225, Collatz value 2,482,111,348)
  is reached by 91 of them. Climbers merge on the way up.
- **The funnel trunk — Proved** (`funnel_trunk`). Every number climbing to a
  peak divisible by 3 without passing it goes through two thirds of the peak.
- **A peak's family is its backward tree below the peak — Measured exactly**
  (`shared_peaks.py`): for the eight largest families below 2^20 the forward
  count and the backward tree count agree exactly. The count itself is
  **Proved** in section 11.
- **Depth against width — Measured** (`funnels.py`,
  `funnel_width_depth.py`). Depth is measured in bits below the peak. Every
  funnel deeper than the square root of its peak is one of 27's small peaks
  (1539, 1215, 297, 117); above peak 40,000 no funnel tested goes below the
  0.518 power of its peak. For large funnels the depth is almost exactly the
  number of bits in the funnel's size (ratio 0.86 to 1.01).
- **The mountain's slope — Measured** (`mountain_slope.py`). Below every giant
  peak the number of climbers halves with each bit of depth (for peak
  4,108,012,983: 38,615, 33,606, 20,691, 11,297, 5,840, 3,033, 1,543, 739, ...).
  Mountains differ only in the size of their summit band.
- **The summit is ladder territory — Measured** (`summit_composition.py`,
  identical for five mountains from 1,373 to 116,128 members). In the band
  within a factor 2 of the peak: 54% ladder members, 33% branch members, 13%
  run members, and only 8% in exit pairs (a pair's partners are one bit
  apart, so a summit member's partner would sit above the peak). Further down
  the slope the mix settles at about half, a quarter, a quarter, matching the
  three loops' odds, with about 38% in exit pairs. A quarter of every mountain
  is in pairs.

## 7. Critical branching, and why base 3 governs the backward tree

- **The exponent — exact equation, Measured constant**
  (`critical_branching.py`). Average a value's backward tree over residues
  with the exact ladder cycle: if its size grows like the room above the value
  to the power s, then (3/2)^s = 3·(1 − 2^(−s)), solved exactly by s = 1. Tree
  size is proportional to room, with constant C between about 2.3 and 3.1 for
  roots near 2^40 and rooms from 2^4 to 2^16.
- **Why depth equals width — Measured.** A funnel's smallest member brings its
  own tree, of size about C times the room above it (ratio 0.9 to 2.3 in the
  deepest funnels), so a funnel's width is about 1.5 to 4 times the room above
  its deepest member.
- **Base 3, not base 2 — Measured** (`ternary_residues.py`, 12,000 roots).
  The root's residue modulo 2, 4 or 16 explains none of the variation in C;
  modulo 3, 9, 27, 81, 243 it explains 1.6%, 3.0%, 4.3%, 6.4%, 8.4%. Average C
  rises with the factors of 3 in the root: 1.9, 3.7, 4.9, 8.9, 10.6, 16.6 for
  0 to 5 factors. Large C always comes with a deep dip below the root, through
  repeated run entries.

So forward paths are decided by base-2 digits and backward trees by base-3
digits. The meeting of the two is where the problem is hard.

## 8. Exact links against random models

`exact_links.py` and `tail_hierarchy.py` compare real backward trees (room
2^10, roots near 2^40) with random models.

- **Measured:** a model with random residues on every rung (no exact links)
  starves 6–7% of trees; with the exact ladder cycle (which makes exit pairing
  exact) none die, and each exact ternary digit moves the median toward the
  real one (1.00, then 1.24, then 1.34 against a real 1.41 to 1.48).
- **Correction recorded.** With 4,000 trees per model it first looked as if
  real trees had fewer giants than every model. With 10,000 trees per model
  that difference disappeared: the exact ladder cycle alone reproduces the
  real tail (share with C above 10: real 4.01%, model 4.01%), and deeper
  digits change only the median.

## 9. The dip law and the n² edge

- **Measured** (`dip_law.py`). The share of backward trees that dip at least
  d bits below their root is about 17%, 3–4%, 1%, 0.3–0.5% for d = 1 to 4,
  roughly 4 times rarer per bit, and does not depend on the room.
- **Heuristic.** If each bit of dip is 4 times rarer, a funnel reaching down to
  the e-th power of its peak occurs with chance about P^(−2(1−e)) for a peak
  P, among about P peaks of that size, so about P^(2e−1) such funnels. That
  grows for e above one half and vanishes below it. The edge at e = 1/2 is a
  peak at the square of the starting number, matching the worst measured peaks
  (section 10) and the deepest funnels (section 6).

## 10. The fair game and how high numbers climb

- **Proved** (`fair_block`): any four consecutive indices starting at a
  multiple of 4 step to four indices adding up to exactly one less. On
  average over residues the loop multipliers (1.5 half the time, 0.75 and 0.25
  a quarter each) average exactly 1.
- **Heuristic with a rigorous form on residue classes.** A fair game obeys
  Doob's inequality: at most a 2^(−d) share of starts can ever climb to 2^d
  times their start. **Measured** (`climb_bound.py`, indices 2^16 to 2^20):
  the real share is about 0.4 times 2^(−d) at every d from 1 to 11.
- **Measured.** The worst peak as a power of the starting index: 1.825 for
  indices 1,024 to 4,095, 1.834 for 4,096 to 65,535, 1.929 for 65,536 to 2^20
  (index 14, the 27 orbit, reaches the 2.78 power).

A bound for every number cannot come from averages: a 2^(−d) share is never
zero, and one runaway number could sit inside every sliver. This is the same
barrier as Tao's "almost all" result.

## 11. The counting formula — Proved

`CollatzHub` proves the exact count of a mountain:

- `counting_step`: for a value below a ceiling and not on a cycle, the number
  of indices reaching it without reaching the ceiling is 1, plus that count
  for its ladder rung, plus for its run entry (two thirds of it, when it is
  divisible by 3), plus for its branch entry (when it leaves remainder 1 on
  division by 3).
- `count_zero_at_ceiling`: at or above the ceiling the count is 0.
- `ladder_sum`: unrolled up the ladder, the count is a sum over the rungs below
  the ceiling of each rung plus its run entry's or branch entry's count.
- A peak's mountain is the count for two thirds of the peak, with the peak as
  ceiling (`counting_formula_check.py`: 116,128 for peak 4,108,012,983, 52,361
  for 2,867,062,959, 7,019 for 20,168,811).

The "not on a cycle" condition cannot be dropped: 1 is its own branch entry.
Every level of the recursion asks a question about one more base-3 digit, so
the formula does not close up into a simple expression.

## 12. Where this meets the literature

| Found here | Known as |
|---|---|
| Hub map, three loops | an accelerated Collatz map; this packaging around the 6n−2 hub is original |
| Residue classes that provably drop (section 4) | Terras's stopping-time sieve; computer verifications (Barina, to 2^71) |
| Neighbors merging (section 4) | coalescence: Garner (1985), Elia and Tucker (2015), LaDue (2018) |
| Ladder chunks (section 5) | the inverse tree; Krasikov and Lagarias's lower bound on its size |
| Forward by base 2, backward by base 3 (section 7) | Lagarias and Weiss (1992), branching models modulo powers of 3 |
| C depending on the root mod 3^j; real trees narrower than models (section 8) | Applegate and Lagarias (1995) |
| Critical branching, peaks near n² (sections 7, 9) | standard predictions of those models |
| Fair game, almost all numbers behave (section 10) | Terras, Everett; Tao (2019) |
| Exit pairing as an exact rule built into the ladder, depth as the bits of width, the summit as ladder territory | not found stated this way; offered as new framings |

Sources: [Lagarias, The 3x+1 problem: an overview](https://arxiv.org/abs/2111.02635);
[Lagarias and Weiss (1992)](https://doi.org/10.1214/aoap/1177005779);
[Applegate and Lagarias, The distribution of 3x+1 trees (1995)](https://projecteuclid.org/euclid.em/1062621078);
[Garner (1985), annotated in Lagarias's bibliography](https://arxiv.org/abs/math/0309224);
[LaDue, Clusters of integers with equal total stopping times](https://arxiv.org/abs/1709.02979);
[Elia and Tucker, Consecutive integers and the Collatz conjecture](https://arxiv.org/abs/1511.09141);
[Barina, Improved verification limit (2025)](https://doi.org/10.1007/s11227-025-07337-0).

## 13. The open part, exactly

Everything structural above holds for every number. The single step that is
missing is a bound for every individual number, not for most of them. In this
page's terms, any one of these would be enough to rule out a runaway number:

- no peak's mountain has more than about the square root of the peak in
  members (equivalently, no funnel reaches below about the square root of its
  peak);
- the ladder sum of section 11 stays below about the square root of the peak
  for every peak;
- some quantity carried along every path that the base-2 and base-3 digits
  cannot keep pushing upward.

All three are open. The averages (sections 7 to 10) say the answer is yes with
room to spare; turning that into a statement about every number is the
Collatz problem itself.

## 14. The rising tide (added later the same day)

Geo's picture: go up the numbers in order and treat everything already settled
as under water. `rising_tide.py` makes the flood exact: it is every value on
the path of any smaller index, so it reaches far above the tide line. When the
tide reaches an index, follow it only until its path touches the flood.

**Measured** for every hub index up to 2^20:

| When the tide arrives, the index is… | Share |
|---|---|
| already wet (a smaller index's path ran through it) | 48.3% |
| dry, but drops straight into the flood without climbing | 25.8% |
| dry, climbs, and meets the flood below its own peak | 0.8% |
| dry, and must climb all the way to its peak first | 25.05% |

On average an index reaches the flood in 1.6 loops (3.5 loops to drop below
its own start). The flood holds 1.7 million values.

What formulas fill with no climbing at all (**Proved**): every odd index
above 1 drops below itself in one loop (`up_only_on_bad_loop`), and every
multiple of 3 is entered from two thirds of itself, a smaller number
(`run_entry`). Together that is two thirds of the number line.

**The pioneers.** The hardest dry indices are the smallest members of giant
mountains: 79,744 must climb 35,953 times its size, 135,136 must climb 30,399
times (the bottoms of the mountains of peaks 2,867,062,959 and 4,108,012,983).
This is forced: if any smaller number had touched the smallest member's climb,
that smaller number would follow the same climb to the same peak and be the
smallest member instead. So a mountain's smallest member, its **pioneer**, can
never meet the flood before the peak, and every other member then joins the
pioneer's trunk below the peak. The rising tide therefore comes down to one
question per mountain: how far below its peak its pioneer sits, which is the
funnel-depth question of sections 6 and 9.

In optimization terms the rising tide is a sublevel-set filtration, the
picture of basins joining as the level rises is a merge tree (a
disconnectivity graph for energy landscapes), and the pioneers are where new
branches of the merge tree start.

## 15. Searching for a Lyapunov score (added later the same day)

Convergence proofs in optimization use a Lyapunov (potential) score that goes
down every step even when the raw value goes up. `lyapunov_search.py` tried
the family: size in bits, plus a credit for each factor of 2 (pre-paying a
run), plus a credit for each factor of 3 (crediting run entries), over every
hub index up to 2^18, block by block (one run plus the drop that ends it).

**Measured:** the credits raise the share of indices whose score drops in one
block from 71.9% to 81.2%, but the worst case never moves: every one of the 35
scores tried still needs 44 or 45 blocks for the hardest indices (135,136 and
180,181, mountain pioneers).

**Why this family cannot work (measured fact, simple reason):** after any drop
the next run's length is fresh, with share exactly one half, a quarter, an
eighth, ... for runs of 0, 1, 2, ..., whatever came before. A score built from
size plus finitely many counts or low digits can be beaten by the next block;
during a run longer than the digits it reads, the size grows by half each loop
while the score's correction cannot keep up. A working score would have to
read an unlimited amount of a number's digits in a way that anticipates the
whole climb, which is the open problem again, stated as a requirement on any
proof.

## 16. Smaller peaks inside a mountain (added later the same day)

A smaller peak inside a mountain is a member where a run ends. Its run entry
(two thirds of it) is smaller and steps straight onto it, so it is always a
member too, and each smaller peak's own sub-mountain lies inside the big one:
mountains nest.

- **Proved** (`sub_peak_rule`): a member ends a run inside the mountain exactly
  when it leaves remainder 3 on division by 6.
- **Measured** (`sub_peaks.py`): in every giant mountain, members split by
  remainder on division by 6 as 1/9 for each even remainder and 2/9 for each
  odd one. So smaller peaks are 2/9 of a mountain, one per 4.5 members:

  | Peak | Size | Smaller peaks | Members per smaller peak |
  |---|---|---|---|
  | 4,108,012,983 | 116,128 | 25,845 | 4.49 |
  | 2,867,062,959 | 52,361 | 11,598 | 4.51 |
  | 413,685,225 | 34,497 | 7,677 | 4.49 |
  | 261,804,123 | 15,513 | 3,435 | 4.52 |
  | 20,168,811 | 7,019 | 1,535 | 4.57 |
  | 1,358,937 | 1,373 | 299 | 4.59 |

  300 random small mountains near 2^30 give 4.7 to 5.0, closing in on 4.5 as
  they grow.
- **Measured: how they nest.** Most smaller peaks have only 1 to 3 members
  below them. For sub-mountains of 4 to 64 members, each sixteen times larger
  size is about 80 to 100 times rarer. At the top, nearly every giant mountain
  has one or two foothills holding about a third of it (45,573 of 116,128;
  12,054 of 34,497; 5,089 of 15,513; 2,694 of 7,019), each with its own
  foothills inside; the mountain of peak 2,867,062,959 is the exception (its
  largest foothill is 8%).

The 2/9 rule fixes how many peaks a mountain has; how their sizes nest is what
decides how deep its pioneer can sit, and that part is not proved.

## 17. Pioneers and their staircase (added later the same day)

- **Where the numbers between a run start and its peak belong — Measured**
  (`interval_owners.py`). Every number has exactly one highest point, so the
  number line splits into mountains with no overlaps; a number with no home
  would be a runaway. Between a trunk run's start and its peak, only 0.08% to
  0.3% of the numbers climb to that peak (942 of 1,090,506 for peak 1,358,937);
  about half go on to higher peaks, about half top out lower, and 28.7% are
  their own peak (they never rise above themselves). A mountain also reaches
  below its run start: 431 of that mountain's 1,373 climbers start below it.
- **The pioneer keeps its title up its staircase — Measured, with a simple
  reason** (`pioneer_staircase.py`). The pioneer of a giant mountain is the
  pioneer of exactly those smaller peaks on its climb that set a new high (13
  of the 22 peaks on the climb of 135,136; 8 of 11 for 56,692; all 8 for
  15,956): it is in each such sub-mountain and nothing in it is lower. Peaks on
  its climb that are not new highs, and every foothill off the staircase, have
  their own pioneers, and those only climb to where they join the trunk.
- **No interception below the peak.** Every value on a pioneer's climb reaches
  1 only through the rest of the pioneer's own path, over its peak, and nothing
  smaller touches the climb before the peak (otherwise that smaller number
  would be the pioneer). So a pioneer's cost is exactly its peak; hand-offs
  happen only sideways and after the peak.
- **Exact:** every ladder rung above the start is odd and the rungs cycle
  through the remainders on division by 3 (`ladder_cycle`), so every third rung
  is a smaller peak; which rung starts the pattern is set by the start's
  remainder on division by 3.
- **Measured** (`pioneer_staircase.py`): about 2% of the smaller peaks in each
  one-bit band below a giant peak have 16 or more members, at every depth; the
  largest foothills sit 1 to 2 bits below the summit.
- **Favors — Measured** (`mountain_favors.py`): crediting each number to the
  earlier path it first links into, owners whose own climb went over a
  thousandfold link about 9 later numbers each, owners with climbs under
  twofold about 1; small climbs still do 83% of all linking up to 2^20.

## 18. How pioneers thin out (added later the same day)

**Measured** (`pioneer_density.py`, hub indices up to 2^22): pioneers are
exactly a quarter of every doubling block (0.250 to 0.253), mostly trivial.
Pioneers whose peak reaches the c-th power of their start grow per doubling
block by about 2^(2−c): 1.65 times per block for c = 1.25 (predicted 1.68),
1.40 for c = 1.5 (predicted 1.41), barely at all for c = 1.75. So pioneers
reaching the square come at a steady rate, and those reaching beyond it thin
out so fast that their total is finite on average (**Heuristic**). Like the
density of primes, this says nothing about a single exceptional number.

## 19. Assuming a runaway (added later the same day)

- **Proved by contradiction (simple):** either there are infinitely many
  pioneers or some pioneer runs away. (The peaks 3, 9, 27, ... each have a
  mountain with a pioneer; finitely many pioneers would force one to pass
  through infinitely many ever-higher powers of 3.)
- **A smallest runaway R** would be even, not a multiple of 3, in an open sieve
  class at every depth, dry forever; bad loops at least 41.5% of its loops (and,
  if they keep their usual half share, the double-divide drop under about 5.4%
  instead of 25%); the pioneer of an endless staircase of record peaks. So
  **if every mountain's pioneer is at least a fixed power of its peak (any
  power, even 0.01), no runaway exists.**
- **Why "all numbers become runaways past some point" is impossible:** a
  number has one path, so 1's tree and a runaway's tree never share a number,
  and 1's own ladder (1, 3, 11, 43, 171, ...) and the ladders of all numbers
  verified below 2^71 reach above every point.
- **Correction recorded.** During the session it was claimed that the density
  results (Terras, Tao) make the runaway set a vanishing share. That is wrong:
  a number can dip below its start and still run away later, so those results
  do not reach the numbers with unbounded paths (see
  [arXiv 2208.11801](https://arxiv.org/abs/2208.11801), section 4).
- **What a runaway's mountains would look like — Heuristic, from measured
  sizes.** Real mountains hold about 1.5 to 4 times peak ÷ pioneer members, so
  a runaway's mountains would keep a fixed share, about 2.5 ÷ R, of all numbers
  below each new peak (about 2/9 of them foothill peaks), while every ordinary
  pioneer's share fades. Two statements together would exclude it: every
  backward tree keeps a fixed share of the numbers below its ceiling, and 1's
  tree holds a share going to 100%. Neither is proved.

## 20. Covering the escape routes (added later the same day)

- **Measured** (`escape_cover.py`): following only the loops each problem-area
  member's digits force (sieve depth 8 to 20, members up to 2^20), the forced
  stretch lands on 1's tree grown to 16 times the range for 76.5% to 87.4% of
  members, and grown to 64 times for 92.3% to 97.0%; every miss is a member
  whose connecting branch rises above the cap.
- **Measured** (`cover_height.py`, members up to 2^24): the height 1's tree must
  reach, as a power of the member, has median 1.12 to 1.15 and 99th percentile
  1.39 to 1.46 (creeping up slowly with depth); the hardest member of each size
  from 1,024 up needs 1.76 to 1.99 (3,315,838 needs 1.994). 1's tree is
  infinite; the power is how high the branch connecting a member to 1 climbs.

## 21. A floor for every backward tree (added later the same day)

`tree_floor.py`: on every ladder, whatever its digits, a branch entry rung is
followed by a run entry rung once every three rungs (**Proved** facts:
`ladder_cycle`, `pairing_is_ladder`). Letting an adversary choose the worst
remainders everywhere gives a tree no real tree can fall below; it grows like
the room to the power **0.437** (**Computed**, a proof in principle; the
adversary calculation is not formalized). This lands on the first classic
bound, Krasikov's x^(3/7) of 1989; Wirsching reached x^0.48, Applegate and
Lagarias x^0.81, Krasikov and Lagarias x^0.84 by making more remainder digits
exact. One more exact digit (division by 9) raises the floor slightly here
(0.44 to 0.46 over a short range). Even x^(1−ε) is a vanishing share, so this
route does not by itself give the fixed share section 19 needs.

## 22. What digits make a climber (added later the same day)

- **Engineered climbs — Proved in essence:** a bad loop uses one binary digit
  and multiplies by exactly 1.5; a drop uses two and never raises the index. So
  from its own digits an index climbs at most by 1.5 per digit: the best is a
  single pure run from 2^b to 3^b, about the 1.585 power.
- **Record climbs go beyond their own digits — Measured**
  (`engineered_vs_records.py`): 79,744 climbs n^0.38 while reading its own
  digits and n^0.55 after they ran out; 3,315,838 climbs n^0.23 then n^0.76.
- **The binary code — Measured** (`climber_digits.py`, top 0.1% of climbers
  among Collatz numbers 2.1 to 4.2 million): at least 80% binary ones ×8.9,
  six or more trailing ones ×8.4, a block of eight or more ones anywhere ×5.0;
  remainders on division by 3, 9, 27, 5, 7 and base-3 digits show nothing.
- **Reproducible — Measured** (`dense_ones.py`, 48-bit numbers ending in binary
  01): with 95% ones, 27.7% reach the 1.3 power of their start (0.02% for
  random digits) and 11.8% the 1.5 power. Blocks of ones are stored runs: each
  launches a run when it reaches the bottom of the number. That climb is
  entirely paid for by the number's own digits (9.2 bits while reading them,
  0.16 after).

## 23. How record climbs use the loops (added later the same day)

**Measured** (`climb_loops.py`, top 200 climbers among hub indices 2^20 to
2^21): bad loops 74% to 77% (52% on ordinary paths), the double-divide drop 5%
to 8% (24% ordinary), runs of 6 or more 13% to 17% of runs (1% ordinary), and
after a run the gentle drop 72% to 77% (50% ordinary). The part after a
climber's own digits run out has the same signature as the part read from
them. Two of the three loops multiply by 3 and so write new digits; only the
double-divide drop writes nothing, and record climbs avoid it.

## 24. The steps of the staircase (added later the same day)

**Measured** (`staircase_steps.py`, every hub index from 2^18 to 2^19, 137,175
records later beaten and 186,690 final peaks): whether a record peak is beaten
again is decided by its remainder on division by 16, not by the run that
reached it or its extra factors of 3:

| Peak mod 16 | Share of beaten records | Share of final peaks |
|---|---|---|
| 5 | 29.6% | 0.0% |
| 13 | 29.3% | 0.0% |
| 1 | 13.2% | 11.9% |
| 15 | 12.9% | 12.5% |
| 3, 7, 9 | 4.4% to 4.7% each | about 18% each |
| 11 | 1.6% | 20.6% |

- **Proved** (`free_step`): a peak leaving remainder 5 on division by 16 reaches
  27/16 of itself three loops later (a three-quarter drop, then two bad loops),
  and one leaving remainder 13 reaches 18/16 of itself two loops later. So
  these are never final peaks: the free steps of the staircase.
- 70% of final peaks are followed directly by the double-divide drop. Valleys
  that recover are mostly shallow (68% within 1 bit) and usually restart with
  a run of 1 (61%).
- **Link to the climb before:** a peak is 3^k·m, so its remainder on division
  by 16 is fixed by the run length k (through 3^k, which repeats every 4) and
  the four binary digits of m just above the run in the run's starting number.
  What lets a climb reach the next level is coded in those four digits, read
  through 3^k; about a quarter of run exits land on a free step.

## 25. Blocks of ones in the row number (Nov 26)

Label: **proved** (Lean: `block_handoff`, `block_chain`, `block_of_ones_drops`), checked against real paths.

Look at a 6n+1 number in a row where n ends in a 0 followed by a block of binary ones, so n + 1 is a power of 2 times an odd number. When the block has at least three ones, five steps (up, halve, up, halve, halve) land on the 6n+1 number of another row. That row's n + 1 is exactly nine eighths of the old one, so its block is three ones shorter. Repeating this, a block is handed down three ones at a time, growing by 9/8 per hand-off. It is a second, slower climbing mode: about 1.125 per three digits, against 1.5 per digit for the 6n−1 bad loop.

Once fewer than three ones are left there is a fixed finish. With two ones left it drops to (27M − 5)/2, where M is 9 to the number of hand-offs times the odd part. With none left it drops to (9M − 7)/2. That finish is below the starting number for every row whose block has 2, 3, 5, 6, 8, 11 or 14 ones, whatever the higher digits are. From 17 ones on (and 9, 12, … in the no-ones-left case) the 9/8 growth outlasts the finish, so the block alone does not settle the row.

Correction: before this was checked, I said that every block of 3t + 2 ones drops right after its runs of 2. That holds only up to 14 ones.

Checked: every number below 3 million that the rule settles (106,583 of them) reaches the predicted value and is below its start. The ledger page marks these rows with the Block of ones rule and shows the hand-off chain in the run readout.

## 26. Pioneer, peak and tide (Nov 27)

For each pioneer (odd, the smallest number whose path tops out at a given highest odd value, with that value above it) three markers: the pioneer, the peak, and the tide, the first value below the pioneer. From there on the path is among numbers already settled. Table: the "Collatz Pioneers" Sheet (all 10,880 below 100,000) and `scripts/collatz/pioneer_markers.py` (all 108,880 below 1,000,000).

**Peak signature (proved).** Write the pioneer as 2^j · m − 1 (j trailing binary ones, m odd). The top of its first climb is 2 · 3^(j−1) · m − 1, so in ternary it ends in at least j − 1 twos. It ends in exactly j − 1 when m is not a multiple of 3, and m always isn't for a pioneer: otherwise the pioneer leaves remainder 2 on division by 3, and such a number is entered from the smaller number two thirds of its double, less a third. Checked: all 78,440 pioneers whose peak is the first climb's top. The binary ones at the start become ternary twos at the top.

**Second climbs (5 and 13 proved; the rest measured).** The exit index 3^(j−1) · m on division by 16 sorts the pioneers. 5 or 13: always climbs above the first peak (the free-step rule, Lean `free_step`), 27,941 pioneers. 3, 7, 11 or 15: never climbs above it in the data (54,642 pioneers), but this is not proved. 1 or 9: either; with more digits, more are settled (on division by 1024 about two thirds are decided). 151 of the 158 pioneers whose peak is above the pioneer to the power 1.5 climb again after the first climb.

**The tide.** Count u odd steps and k halvings from the pioneer. The value is above 3^u / 2^k times the pioneer, so:
- (proved) the tide never comes while 3^u is at least 2^k;
- (proved) the tide comes right after a halving, since an odd step only makes the number larger;
- (measured, every pioneer below 1,000,000) it comes with the balance k − 1.585 u between 0 and 1 bit, and tide ÷ pioneer is within 0.002 of 2 to the minus balance. That the tide always comes at the first moment 3^u falls below 2^k is Terras's coefficient stopping time conjecture (1976), open.

**Debt from the top.** At the peak the path owes a debt in bits: 1.585 × (odd steps up) − (halvings up), about log2(peak ÷ pioneer). On the way down each odd step adds 1.585 to the debt and each halving pays off 1, and the tide comes when the debt is first paid. So steps down and odd steps down are tied to the debt at the peak, not separate facts. Examples from a first-climb peak: with two trailing ones the debt is about 0.585 bits. A steep exit (three halvings after the odd step, paying 1.415) reaches the tide at once: every pioneer leaving remainder 3 on division by 16 meets the tide at (9x + 5)/16 four steps after its peak. A gentle exit (two halvings, paying 0.415) needs a second drop: remainder 11 on division by 32 meets it at (27x + 23)/32. Every halving count on the way down is read from the binary digits of the number reached, so the whole trip to the tide is fixed by the pioneer's last digits (the row-pattern rule, seen from the top).

**Not a digit rule: being a pioneer.** No ending of up to 14 binary digits makes a number always a pioneer, and a growing number of endings never are. Being a pioneer depends on every smaller number. A pioneer's last ternary digit is never 2.

## 27. One-drop mountains (Nov 27)

Label: **proved** (Lean: `climb_formula`, `halving_formula`, `one_drop_tide`), checked both ways by `scripts/collatz/one_drop.py`.

Take an odd number with j trailing binary ones, written 2^j · m − 1. Its climb is forced: j climbs (up, halve) in 2j steps reach 3^j · m − 1, with no choices along the way. What happens next is one drop of some number of halvings. Let h be the fewest halvings that outweigh the climb (the smallest h with 3^j below 2^(j+h)): 1, 2, 2, 3, 3, 4, 5, 5, 6, 6, 7, 8, … for j = 1, 2, 3, …

- If the last h binary digits of m are the last h digits of the 2-adic number 1/3^j, the top 3^j · m − 1 is divisible by 2^h, so the drop has at least h halvings, and after exactly 2j + h steps the number is (3^j · m − 1)/2^h, below its start. The mountain meets the tide in a single drop.
- If they are not, the drop has fewer than h halvings and lands above the start (the climb outweighs it), so it does not meet the tide in one drop.

(For a handful of the smallest m the halvings do not quite outweigh the "−1"s; the Lean statement carries the exact condition 3^j · m + 2^h ≤ 2^(j+h) · m.)

The endings form a repeating pattern, not a list to be searched: the 2-adic digits of 1/3^j repeat, after the first, every 2 · 3^(j−1) digits. For j = 1 they are …10101011: the same alternating 1, 0 that sets the first run in the row patterns of the 6n+1 column. The digits m must end in for j = 1 to 8: 1, 01, 11, 001, 011, 1001, 00011, 00001.

Examples. j = 1 is the rule for remainder 1 on division by 4. j = 2 (m ending in 01) is the family x ≡ 3 mod 16 with tide (9x + 5)/16 from section 26. j = 3 (m ending in 11) gives x ≡ 23 mod 32 with tide (27x + 19)/32 after 8 steps.

What this gives the tide program: every climb length has its own exact one-drop class, a fixed share 2^(−h) of the numbers with that many trailing ones, read from the number with no looking ahead, for climbs of any length. Two-drop mountains are the same construction one level up: after the first drop the number reached has its own trailing ones and its own class.

## 28. Mountain types and the bases that fit them (Nov 27)

Script: `scripts/collatz/mountain_types.py` (every odd number below 2^22).

**Which base.** Powers of 2 decide what a number does next (each halving reads one binary digit). Powers of 3 record what it has done (each odd step multiplies by 3). Base 6 fixes only the last digit: every peak ends in 5 in base 6, because every peak is a 6n−1 number. Base 16 decides the first two moves after a top (the exit table). No fixed base is enough: a trip with u odd steps reads about 2.6 u binary digits. The language in which the patterns repeat is binary digits of fractions whose denominators are powers of 3.

**Mountain types.** Write a trip to the tide as blocks "climb j, drop d" (j odd steps with single halvings between, then d halvings). Each type of trip is exactly one ending of binary digits, and that ending is the 2-adic digits of a fraction whose denominator is 3 to the number of odd steps, so it repeats (Terras 1976; the one-drop types are section 27). With 3 to 5 odd steps:

- 3: climb 3 drop 3 (ending 10111); climb 2 drop 2, climb 1 drop 2 (01011)
- 4: climb 4 drop 4 (0001111); climb 3 drop 2, climb 1 drop 3 (0000111); climb 2 drop 2, climb 2 drop 3 (0111011)
- 5: climb 5 drop 4 (01011111); climb 4 drop 3, climb 1 drop 2 (01001111); climb 4 drop 2, climb 1 drop 3 (10101111); climb 3 drop 2, climb 2 drop 3 (00100111); climb 3 drop 2, climb 1 drop 2, climb 1 drop 2 (11000111); climb 2 drop 2, climb 3 drop 3 (11011011); climb 2 drop 2, climb 2 drop 2, climb 1 drop 2 (01111011)

The number of types for 1, 2, 3, … odd steps is 1, 1, 2, 3, 7, 12, 30, 85, 173, 476: OEIS A100982. Mike Winkler (arXiv 1504.00212, 1709.03385) gives a recursive tree that generates them. So this level is known; our block language and the one-drop family (section 27, in Lean) are a slice of it in Geo's terms.

**Time to the tide is quantized.** Every odd number below 2^22 meets the tide after exactly u + ⌊u · log2 3⌋ + 1 steps, where u is its number of odd steps: 3, 6, 8, 11, 13, 16, 19, 21, 24, 26, … (OEIS A020914). The tide cannot come sooner (proved, section 26); that it never comes later is Terras's coefficient stopping time conjecture, open.

## 29. Building a mountain block by block (Nov 27)

Label: **proved** (Lean: `block_step`, `block_landing`, `block_ending_lift`, `two_blocks`).

A mountain is a chain of blocks, each "climb j, drop d". Four facts make the chain exact:

1. **One block.** From 2^j · m − 1 the climb is forced to 3^j · m − 1; if that top is 2^d times a number c, the drop of d halvings lands on c. Steps: 2j + d.
2. **Where it lands.** The landing point is the start of the next block, a number 2^(j₂) · m₂ − 1 with j₂ trailing ones, exactly when 3^j · m + 2^d = 2^(d + j₂) · m₂ + 1.
3. **The ending is built from the previous one.** Two starts satisfying the same block equation agree in their last D + t binary digits (D = d + j₂) exactly when their landing points agree in their last t. So the binary ending of a whole mountain type is: the first block's D digits (fixed by the block), then the next block's ending carried back through the block, digit for digit. Nothing is lost and nothing is left free, because multiplying by 3 can be undone on binary digits (3 is odd).
4. **Blocks compose.** The steps add, and the second block starts where the first lands.

Together: every mountain type, however many blocks, has exactly one binary ending, of length the total halvings, assembled block by block. Section 28's table is what this produces for 3 to 5 odd steps; the counts are OEIS A100982 (Winkler's tree builds the same classes). The question left open is whether a chain of blocks that never reaches the tide can exist: by fact 3 it would be a whole number whose binary digits match an endless chain of block endings, and ruling that out for every whole number is the conjecture itself.

## 30. The cycle equation (Nov 27)

Label: **proved** (Lean: `shape_landing`, `cycle_equation`, `cycle_shape_tests`).

Write the shape of any run of steps as its order of odd steps and halvings. Then:

- **Where a shape lands.** If the shape has U odd steps and K halvings, 2^K times the number reached is 3^U times the start, plus a constant c that depends only on the order of the steps, not on the start. (The block-landing rule of section 29 is the one-block case.)
- **The cycle equation.** If the run comes back to its start, then (2^K − 3^U) × start = c. So a cycle of a given shape exists only if c ÷ (2^K − 3^U) is a whole number, and then that whole number is its start.
- **Tests.** Up, halve, halve, up, halve, halve: c = 7, 2^4 − 3^2 = 7, start 1 (the loop 1, 4, 2 gone round twice). Climb 2, drop 3 (up, halve, up, halve, halve, halve): c = 5, and 5 ÷ 7 is not whole, so no number has that shape as a cycle.

This puts the "no cycle" half of the problem in block language as one exact equation per shape. Ruling out every shape is still open; Hercher (2023) shows a cycle would need at least 92 climb-and-drop passages.

## 31. Shadows of the negative cycles (Nov 27)

Label: **proved** (Lean: `climb_formula`, `block_handoff`, `neg17_handoff`, `neg17_chain`); script `scripts/collatz/shadows.py`.

The map x → x/2, 3x + 1 on all whole numbers, negative included, has four cycles besides 0: the positive 1 → 4 → 2 → 1, and on the negatives −1 → −2 → −1, −5 → −14 → −7 → −20 → −10 → −5, and the 18-step cycle of −17 (−17, −50, −25, −74, −37, −110, −55, −164, −82, −41, −122, −61, −182, −91, −272, −136, −68, −34). Each cycle has u odd steps and k halvings.

**The shadow rule.** A positive number that agrees with a cycle member a in its last k (or more) binary digits, x = a + 2^k · y, follows the cycle's steps once and lands on a + 3^u · y: it is scaled by 3^u/2^k about the cycle and agrees with a in k fewer digits. Repeating, it follows the cycle as long as the agreement lasts.

- Shadow of −1 (u = 1, k = 1, ×3/2 per digit): the climb. Trailing binary ones are agreement with −1 = …1111. This is the run formula.
- Shadow of −5 (u = 2, k = 3, ×9/8 per three digits): the block of ones (section 25). Its hand-off is `block_handoff`.
- Shadow of −17 (u = 7, k = 11, ×2187/2048 per 11 digits): new, `neg17_handoff` and `neg17_chain`.
- Shadow of 0 (halving) and of the positive cycle 1 → 4 → 2 → 1 (×3/4): these shrink, and they are the rules for even numbers and for remainder 1 on division by 4.

**What it explains.**
1. Every slow way to stay high is a shadow of a negative cycle, because those are the cycles whose factor 3^u/2^k is above 1.
2. The sliver's endings are these shadows. On division by 32 the sliver uses exactly the endings …00111, …01111, …11011, …11111, which are the endings of −25, −17, −5 and −1 (members of the −17, −5 and −1 cycles). Every sliver number below 3 million agrees with some negative-cycle member in at least its last 5 binary digits.
3. Why no rule that reads only a finite ending can close the sliver: −5 and −17 never drop, and at every depth their endings are shared by positive numbers, which therefore cannot be settled by their ending alone. A rule that closes the sliver has to use what makes a positive number different from −5 or −17: its binary digits eventually turn into all 0s on the left, where theirs are all 1s. So every shadow a positive number follows must break off within its own digits.

## 32. The digit carry law, and where a shadow breaks off (Nov 28)

Label: **proved** (Lean: `digit_carry`), the rest as marked.

**The digit carry law (proved).** Run some steps from r, with U odd steps and K halvings. Any number that agrees with r in its last K + 1 binary digits, r + 2^(K+1) · q, makes the same steps and lands on the same place plus 2 · 3^U · q. The unread digits q ride along: multiplied by 3 at each odd step, moved down one place at each halving. (This is the classical fact, Terras 1976 and Everett 1977, that a number's last digits fix its first steps, written for the plain 3x + 1 map with the carried part made exact.)

**Where a shadow breaks off (proved, from the carry law and section 31).** A positive x that agrees with a negative-cycle member a in exactly K binary digits follows the cycle while the agreement lasts, then lands on a point of the cycle plus 3^U times its unread digits. The digit where the agreement ends is where its path first leaves the cycle's pattern: the cycle wanted an odd step and it gets a halving, or the other way round.

**How long a shadow can last (proved, simple).** A positive x agreeing with a negative a in its last K digits has x − a = 2^K · y with y at least 1, so 2^K ≤ x + |a|: a shadow lasts at most about as many digits as x has. So one shadow lifts a number at most to about x^1.585 (shadow of −1, the climb; this is the climb bound found earlier), x^1.057 (−5) or x^1.009 (−17).

**Why that does not finish the argument.** The hope was that a positive number, having only so many digits, runs out of shadows. It does not run out, because climbing makes new digits: each odd step multiplies by 3 and adds about 1.585 digits, while each halving removes one. After a shadow breaks, the number's next ending comes from 3^U times its unread digits, digits the climb has just manufactured. So "positive numbers have finitely many digits" by itself only returns the balance between 1.585 digits made per odd step and 1 used per halving, the same balance as the debt of section 26. A closing rule has to say something about the digits that multiplying by 3 produces, not just count them.

## 33. Why the sliver exists: the fork at each power of 2 (Nov 28)

Label: **proved** (the classical digit-by-digit fact of Terras 1976, here stated as two rules per level and checked for every ending up to 2^20), not yet in Lean.

Use the step that reads one binary digit at a time: odd x goes to (3x + 1)/2, even x to x/2. An ending of n digits fixes the first n steps. Call it a survivor at level n if none of those steps has dropped the number below its start (that is, 3^(odd steps) stayed above 2^(steps) all the way). Going from 2^n to 2^(n+1), each survivor has two children, its ending with a 0 or a 1 put in front.

- **Rule 1 (the same at every level).** Exactly one of the two children takes an odd step next, and that child always survives. Which digit it is: write the n-step landing point as L. With the new digit b, the landing point is L + 3^(odd steps) · b, so the parity flips with b; the odd child is the one whose new digit is the opposite of L's last digit. This is the bit flip: at every level one choice of the next digit keeps the climb going.
- **Rule 2 (particular to the level).** The other child halves next, and it survives exactly when 3^(odd steps so far) is above 2^(n+1). So whether a survivor keeps both children or only one depends only on its number of odd steps u and the level n: both when u is above (n + 1) × log3 2 = 0.6309 (n + 1), one otherwise.

**Why the sliver exists.** By rule 1 every survivor always has a surviving child, so the sliver can never empty at any level: there is always a digit that keeps it climbing. Following the odd child at every level forever traces the binary digits of a number that never drops; choosing it every time gives −1 (…1111, the endless climb), and the negative cycles −5 and −17 are other such endless branches. That is why the endings of the negative cycles appear in the sliver at every level (section 31).

**What changes from level to level.** Only rule 2's threshold, (n + 1) × 0.6309. Because log3 2 is irrational, the threshold never repeats a pattern exactly; the levels where 2^(n+1) comes closest to a power of 3 (8 against 9, 2048 against 2187) are where the halving children nearly all die, and those are the lengths of the −5 and −17 cycles. The counts per level, 1, 1, 2, 3, 4, 8, 13, 19, 38, 64, 128, 226, 367, 734, …, follow from the two rules alone (OEIS A076227).

**What this means for a whole number.** A positive number's digits are a single path down this tree, one digit per level. It stays in the sliver only while its actual digit at each level is a surviving choice. Its digits eventually become all 0s on the left. So the question is whether a path whose digits are eventually all 0 can keep landing on surviving choices forever; rule 1 says which digit survives at each level, and it is the opposite of the last digit of the landing point L, which the earlier digits decide.

## 34. No ending forces a pioneer (Nov 28)

Label: **proved** (on paper, below); checked by `scripts/collatz/non_pioneer_ending.py` for 1,200 random endings of 6 to 18 digits. Not yet in Lean. This replaces the earlier statement (section 26) that was only measured.

**Claim.** For every ending of binary digits there is a number with that ending that is not a pioneer. So whether a number is a pioneer can never be read from its ending, however long.

**Proof.** Even endings are never pioneers, so take an odd ending e of k digits. Use the step that reads one digit at a time (odd x to (3x + 1)/2, even x to x/2).
1. Each digit after the ending chooses the parity of the next step freely: putting digit b in place i changes the value after i steps by 3^(odd steps) × b, an odd multiple of b, so it flips the next step's parity (the carry law).
2. Choose digits that make the next steps halvings until 3^(odd steps) is below 2^(steps)/8. Then the number is below its start x (the small constant in the step formula is less than 3^(odd steps), which is less than x/8 once the number has that many digits). Call the value reached w; w < x.
3. Then choose digits that make the next steps odd until 3^(odd steps)/2^(steps) is more than four times its largest value before. Every odd value from here on is above every odd value before the drop.
Finally put one more 1 digit above all the chosen ones: it changes none of the steps chosen (carry law) and makes x at least 2^(steps), which the size comparisons in steps 2 and 3 use.
4. So x's highest odd value P comes after it dropped to w. The path of w is the rest of x's path, so w reaches P too, and w is smaller than x. So x is not the smallest number with highest odd value P: it is not a pioneer.

Example: ending 11011 gives 3,676,475 (binary 1110000001100100111011), which drops to 2,326,520 before its highest point.

The other direction does not hold: some endings are never pioneers (anything leaving remainder 1 on division by 4, or 2 on division by 3). So an ending can rule pioneers out, but never in.

## 35. Stage B: the base-3 side, and where it meets the literature (Nov 28)

Labels as marked. Lean: `base3_law`.

**Rounds.** In stage B the trip runs in rounds: a number y with b binary digits reads them all in b one-digit steps (u odd), landing on (3^u · y + offset)/2^b, the top part of 3^u · y. It grows only if u is above about 0.63 b. (27: seven rounds, odd shares 0.80, 0.71, 0.75, 0.67, 0.80, 0.50, 0.40.) The offset is under 2/2^u of the main term (proved: an odd step with a odd steps after it adds at most ½ × (3/2)^a to offset/2^b, so offset/2^b < (3/2)^u, while the main term is at least 3^u/2), so size is set by 3^u/2^b alone.

**The base-3 law (proved, Lean `base3_law`).** 2^K times the landing point leaves the same remainder on division by 3^U as the offset. So the landing point's last U base-3 digits are set by the offset alone, and its last m base-3 digits by the last m odd steps alone (checked on 20,000 random cases). Base 2 steers what a number does next; base 3 records what it just did. Mod 3: after an odd step followed by h halvings the number leaves remainder 1 if h is even and 2 if h is odd; never 0.

**Literature, as springboard.**
- Tao (2019) works exactly on this base-3 side: his "Syracuse random variables" are the offset read modulo powers of 3, and his key estimate is that they spread out almost evenly. That gives "almost all", not "all".
- Lagarias's Periodicity Conjecture (1985; Bernstein–Lagarias 1996): every rational 2-adic number has an eventually periodic parity vector. It would imply no divergent trajectories. In our terms: a runaway would be a whole number whose path through the fork table never repeats, while the shadows of −1, −5 and −17 are the paths that repeat for ever. So the runaway door is that conjecture's door.
- Furstenberg's ×2, ×3 theorem (1967): an infinite closed set unchanged by both doubling and tripling is everything. Stage B is a ×3-and-halve process; showing the set of endless survivors has to respect both operations would be the rigidity route. A direction only.
- Senge–Straus (1973) and Stewart (1980, effective, via Baker): only finitely many numbers have few non-zero digits in both base 2 and base 3, "two miracles cannot happen simultaneously". A long chain needs a base-2 miracle (a high odd share, shadows of −1, −5, −17) while its base-3 ending is fixed by short offsets; a proof along these lines would have to make that second miracle precise. A direction only.
- Conway (1972): general maps of this kind can be undecidable, so a proof must use something particular to 3 and 2 (a power of 2 is never a power of 3; the loops −1, −5, −17). The base-3 law and the shadow rule are of that kind; most counting rules are not.

**A path tried and dropped (measured).** Do smaller numbers join a sliver path early (merging from below on a descent)? Below 3 million, the first such merge comes at a median 97% of the way to the tide; 2,158 of 26,189 have none before it. So merging does not shorten stage B in a useful way.

**Size of the endless survivors (derived).** The exact survivor counts grow like (2 × 0.966)^n, so the set of 2-adic numbers that never drop has dimension about 1 + log2 0.966 ≈ 0.95 inside the 2-adic integers: large, but containing no whole number if the conjecture holds.

## 36. Base 6: the n register, and how it splits (Nov 28)

Labels as marked; script `scripts/collatz/base6_split.py`.

**The n register (checked on 200,000 numbers; follows from x = 6n + r).** n is x written in base 6 without its last digit. Odd boxes always go to 6n − 2 and write a base-3 digit onto n: 6n − 1, 6n + 1, 6n + 3 give new n = 3n, 3n + 1, 3n + 2. Even boxes halve n and read its last binary digit, which picks the branch (6n − 2: n even to 6n − 1 with n/2, odd to 6n + 2 with (n − 1)/2; 6n + 2: even to 6n + 1 with n/2, odd to 6n − 2 with (n + 1)/2; 6n: even to 6n with n/2, odd to 6n + 3 with (n − 1)/2).

**Every step in base 6 (proved, one line each).** x/2 = 3x/6 and (3x + 1)/2 = (9x + 3)/6: multiply by 3, or by 9 and add 3, then drop a base-6 digit, which is always 0. The hub moves likewise: n even, 9n/6 (×1.5); n ≡ 1 mod 4, (27n + 9)/36 (×0.75); n ≡ 3 mod 4, (9n + 9)/36 (×0.25). Each multiplies by a power of 3 and drops one or two base-6 digits, all exact.

**The split (proved; checked).** A base-6 ending of n is the same thing as a base-2 ending and a base-3 ending together (6^m = 2^m · 3^m). The moves are chosen by n's remainder on division by 4, a base-2 fact, and multiplying by 3 can be undone on base-2 digits, so the base-2 part runs on its own: the same last binary digits give the same moves (checked for 8 moves on 20,000 pairs). The base-3 part never chooses a move; after enough tripling moves it is fixed by the moves themselves (the base-3 law; checked for all 656 six-move words seen). So the base-6 table is the base-2 fork table driving a base-3 record table, with no feedback from base 3 to base 2.

**What that means.** No rule can come from base-6 endings that is not already in the base-2 table: looked at through endings, the two bases do not constrain each other. They are tied together only by being the same whole number, through its actual size. That is exactly why results like Senge–Straus need Diophantine tools (Roth, Baker) rather than congruences, and it says where a two-bases rule for the sliver would have to come from: size, not endings.

## 37. The size path: where two bases meet through size (Nov 28)

Labels as marked; script `scripts/collatz/round_independence.py`.

Section 36 showed the two bases meet only through the number's actual size. Following that:

**Where size gives leverage, and where it does not (proved, simple).** After K one-digit steps with U odd, 2^K × (landing point) − 3^U × (start) = offset, a sum of U terms 3^i · 2^j. When the landing point is the start (a cycle), this is one equation in one unknown, and Baker's theory of how close 3^U can come to 2^K gives real bounds: this is the machinery behind the 92-block result. When the trip does not repeat, the start and the landing point are two independent whole numbers, and the equation forces no closeness between powers at all. So size bites on cycles, not on runaways.

**The sign of the offset (proved).** For a positive number the offset only ever pushes it up; for a negative number it pulls it toward zero. That is why the negative loops can exist with 3^U above 2^K (−1: 3 against 2; −5: 9 against 8; −17: 2187 against 2048), and why a positive cycle needs the opposite, 2^K above 3^U, held up only by its offset (start = offset/(2^K − 3^U)). So no positive cycle can be a repeat of a negative loop's pattern: the shadows that build the sliver are growth patterns, and a positive cycle would have to be a shrinking pattern held up by its +1s.

**Do rounds stay up together (measured)?** For each number that survives its own length (a stage-B entrant), check whether the number its round lands on also survives its own length, and compare with the share of survivors at that length. From 2^12 to 2^20 the ratio is 1.04, 1.03, 1.12, 0.86, 0.91, 0.95, 1.01, 1.03, 0.89: no sign of rounds helping or hindering each other. Consecutive rounds behave as if independent, the same thing Tao's mixing estimates express.

**Where that leaves the size path.** For cycles it leads to the known Diophantine route. For runaways it gives no round-by-round leverage: a runaway would be a number winning a fair-looking game round after round, and ruling that out needs an argument about the whole trip at once, not about consecutive rounds. That is the periodicity-conjecture side of section 35.

## 38. Lean catch-up (Nov 28)

Into Lean, all built clean with the standard axioms: `peak_signature` (section 26), `short_descents` (sections 26 and 27), `climbs_never_merge` and `drop_onto` (coalescing only on the way down; how a climb collects larger numbers), `shadow_length` (section 32), `base6_steps`, `hub_base6` and `n_register` (section 36), and, with the one-digit step `syr` and its odd-step count `tOdd`, `syr_carry`, `ending_decides` and `fork_rules` (section 33). The shape's constant is renamed `shapeOffset`, the name used in the notes since section 35.

**What `ending_decides` gives the records.** The stopping-time records (3, 7, 27, 703, 10,087, 35,655, … up to 13,421,671 below 2^24) are where the smallest surviving ending changes as the level grows. Surviving k steps in the sense "3^(odd steps) stays at least 2^(steps)" is decided by a number's last k binary digits, so the smallest number that survives k steps in that sense is the smallest surviving ending at level 2^k. That is exact. The records of the actual first drop below the start agree with it whenever the first drop comes at the balance point, which is Terras's open conjecture (section 26), so the record statement for actual stopping times rests on it.

**Not in Lean, and why.** "No ending forces a pioneer" (section 34) and "if every pioneer reaches the tide, so does every number with a peak" need a definition of a path's highest point, which only exists for paths known to stop climbing; both stay on paper for now.

## 39. A certificate for Terras's conjecture (Nov 28)

Label: **proved** (Lean: `syr_landing`, `offset_third`, `terras_certificate`); checked by `scripts/collatz/terras_certificate.py` for every odd number below 100,000,000.

**The conjecture (Terras 1976).** With the one-digit step (odd x to (3x + 1)/2, even x to x/2), the stopping time of x is the first step at which the number is below x, and the coefficient stopping time is the first step n at which 3^u < 2^n (u odd steps so far), the balance point. The first can never come before the second, because the number is at least x · 3^u/2^n. The conjecture is that they are always equal for x ≥ 2. It would rule out cycles other than 1, 2; it says nothing by itself about runaways.

**Taking 3^u out of the offset (proved).** After n steps, 2^n × (number reached) = 3^u · x + offset (`syr_landing`), and the offset is a sum over the odd steps of 3^(odd steps after it) × 2^(steps before it). Each term carries most of the 3^u, so the trip acts like starting from x + s and multiplying by 3^u/2^n, with s = offset/3^u.

**Each +1 is worth at most a third (proved, `offset_third`).** Before the balance point the path has not dropped, so just before each odd step 2^(steps so far) is at most 3^(odd steps so far). That makes each odd step's share of s at most 1/3, so s ≤ u/3, that is, 3 · offset ≤ u · 3^u. This replaces the cruder bound offset/2^n < (3/2)^u.

**The certificate (proved, `terras_certificate`).** At the balance point the number is below x whenever u · 3^u < 3x (2^n − 3^u). In words: whenever x is at least u / (3 (2^B − 1)), where B = n − u log2 3 is the balance left over (between 0 and 1). For every such x the actual first drop comes exactly at the balance point, so Terras's conjecture holds for it, with no need to follow its path past what the condition reads.

**How far it reaches (checked).** Every odd number from 3 to 100,000,000 except **27, 47 and 63** satisfies the condition; for those three (27's family again) the conjecture still holds, but only by following the path (27 reaches 23 at step 59, where s is only 2.445 against the bound 12.3).

**What a failure would need.** For Terras's conjecture to fail at x, the trip to the balance point would need more than about 3x (2^B − 1) odd steps: either a trip whose length is comparable to x itself (not to its number of digits), or a balance B extraordinarily close to 0, which needs a power of 2 extraordinarily close to a power of 3 and is limited by Baker's theory of linear forms in logarithms. Combining the certificate with a Baker-type lower bound on B would turn this into: Terras's conjecture can fail only for numbers whose coefficient stopping time is at least a fixed power of the number itself. That last step is not done here.

(I have not seen the bound s ≤ u/3 or this certificate stated in this form; the underlying idea of comparing the offset with the gap 2^n − 3^u is standard.)

**Combining with a power gap (proved conditionally, Lean `terras_needs_long_trip`).** Take as a hypothesis, `PowerGap C μ`, an outside result: whenever 3^u < 2^n with u ≥ 1, the gap 2^n − 3^u is at least 3^u / (C · u^μ). Baker's theory of linear forms in logarithms proves this for some constants, and Rhin (1987) gives a linear independence measure ν(1, log 2, log 3) ≤ 7.616, so an exponent μ a little above 7.6 for large u (the constant C then covers the finitely many small cases). The hypothesis is named in the claim, not proved here. Under it: at the balance point the number is below its start whenever C · u^(μ+1) < 3x. So Terras's conjecture can fail at x only if the trip to the balance point has at least (3x / C)^(1/(μ+1)) odd steps, a fixed power of x itself, roughly x^0.115 with Rhin's exponent. Observed trips grow only in proportion to the number of digits of x.

## 40. Paradoxical sequences and the two climbs (Nov 29)

Labels: the finite-block law is **proved** (Lean `paradox_block`); everything else in this section is **measured**, by `scripts/collatz/paradox_climbs.py` (under a second).

**The object (Rozier and Terracol, arXiv 2502.00948, Discrete Mathematics 2026).** With the one-digit step, a trip of j steps from n with q odd steps is paradoxical when 3^q < 2^j (the growth factor has gone below 1, so the balance point of section 39 has passed) and yet the number reached is at least n. A failure of Terras's conjecture would be one, and so would any cycle other than 1, 2. They prove there are exactly 593 paradoxical trips from starts up to 4614 (550 distinct starts) and none from any other start below about 2.8 × 10^19, and that finitely many in all would give the Collatz conjecture. Recomputed here: 593 and 550, with only seven (j, q) pairs: (8, 5), (27, 17), (46, 29), (54, 34), (65, 41), (73, 46), (92, 58).

**The finite-block law (proved).** Fix an ending r and a length j whose growth factor is below 1. Every number r + 2^j · t takes the same j steps (`ending_decides`), and by the carry law it lands 3^q · t above where r lands, while it started 2^j · t above r. So it comes back up to its start exactly when r + (2^j − 3^q) · t is at most where r lands: an initial block of the class, and finitely many for each pattern. The denominator 2^j − 3^q is the same one as in the cycle equation and in `PowerGap`, which is why only (j, q) where 3^q is unusually close to 2^j can host paradoxical trips at large starts.

**Through the mods (measured).** The starts show no pattern: every remainder on division by 6 occurs (88 to 118 each) and all 24 remainders on division by 24 occur. The ends are never multiples of 3 (exact: after an odd step a multiple of 3 never returns, and every paradoxical trip has one).

**The two climbs (measured, all 593).** Every trip of 27 or more steps (588 of them) runs through 137, 206, 103, 155, 233 on the path of 27 and ends on that path, during its climb to 4616. The other 5 (j = 8) run through 11, 17, 26, the climb of 7. Since an end lies on 27's climb and must be at least its start, no start of a long trip can exceed 27's peak, 4616; the largest start is 4614.

**What drives the climbs (measured, in hub indices).** The bad-loop runs on the path of 27 are 2·7 → 3·7, 2^4·1 → 3^4·1, 2·23 → 3·23, 2^2·13 → 3^2·13, 2^3·11 → 3^3·11, 2^2·21 → 3^2·21, 2·71 → 3·71, 2^5·5 → 3^5·5, 2^3·57 → 3^3·57, 2^2·3 → 3^2·3, each the run formula of section 2. The climb of 7 is the single run 2^2 → 3^2. 27, 47 and 63, the only odd numbers below 10^8 that the section 39 certificate misses, all lie in 27's family.

**What is open.** The list is complete below 2.8 × 10^19, so "every paradoxical trip rides the climb of 7 or of 27" is exact there. Nothing shown here rules out a third climb far out. In this language, Terras's conjecture and the finiteness of paradoxical trips both ask why no other path has bad-loop runs long and well-placed enough to carry a start back above itself after its balance point.

## 41. Working backward from the tide (Nov 29)

Labels as marked; script `scripts/collatz/tides_backward.py` (about 10 s).

**Backward from a tide is exact.** Fix a tide value and a first-drop step pattern (u odd steps, k steps). At most one start makes that trip to that tide: start = (2^k × tide − offset) / 3^u, a whole number exactly when the tide lies in the pattern's class modulo 3^u. A whole class of starts modulo 2^k lands on a whole class of tides modulo 3^u, the next member up landing 3^u higher (the carry law). Every odd start of a tide lies between the tide and twice it (the step before the tide is an even number at least the start), so every tide has finitely many odd starts, all of them listable. Every tide also has the even start twice itself.

**Which tides have an odd start, by remainder on division by 3** (all tides up to 1,000,000):
- remainder 0: none (proved: after an odd step a multiple of 3 never returns);
- remainder 1: all, from 4 on (proved: (4L − 1)/3 takes one odd step and one halving and lands on L);
- remainder 2: exactly the union of the classes filled by first-drop patterns, one class modulo 3^u per pattern, each from its smallest member on. The first are 2 mod 9 (starts 3 mod 16), 5 mod 81, two classes mod 729, eight mod 2187. 135,334 of 333,332 such tides up to 1,000,000 (40.6%) have an odd start; the rest have only the even one. Every remainder-2 pattern ends with an even number of halvings after its last odd step (2, 4, 6 or 8 seen): the base-3 law of section 35 read at the tide.

**Which odd-step counts add tides (measured, every pattern up to u = 17).** New remainder-2 classes, not inside an earlier one, come only at u = 2, 4, 6, 7, 9, 11, 12, 14, 16: exactly the u where floor(u · log2 3) jumps by 2, so one more odd step forces two more steps before the drop. At u = 3, 5, 8, 10, 13, 15, 17, where it jumps by 1, every pattern's class lies inside one already found. Not proved.

**Where it meets the literature.** Growing the backward tree from 1 is the classical inverse-tree approach (Crandall; Applegate and Lagarias; Krasikov and Lagarias, at least x^0.84 of the numbers below x reach 1, still the published record). Starting backward from tides instead of from 1 restates the conjecture as: every number above 2 is the start of a first-drop trip, so the backward images of the tide classes cover everything.

## 42. Sliver numbers and their tides: the same quotient on both sides (Nov 29)

Label: **proved** (on paper, below); checked by `scripts/collatz/sliver_tides.py` for every odd start below 3,000,000. In Lean since Nov 30 for every start and every number of steps: `same_quotient` in node `CollatzLaws` (section 52).

**The law.** Let an odd start n reach its tide L in k one-digit steps with u odd steps. Then floor(n / 2^k) = floor(L / 3^u).

**Proof.** Write n = r + 2^k · t with 0 ≤ r < 2^k. Every whole number in the class of r modulo 2^k, negative ones included, takes the same k steps (the carry law holds for all integers), and the member r + 2^k · s lands on L + 3^u · (s − t). Take the negative member r − 2^k: on the negatives the step stays negative (odd x ≤ −1 goes to (3x + 1)/2 ≤ −1, even x to x/2 < 0), so it lands below 0: L − 3^u · (t + 1) < 0. The member r ≥ 1 lands at or above 0 (a positive number never reaches a negative one): L − 3^u · t ≥ 0. So L = ℓ + 3^u · t with 0 ≤ ℓ < 3^u, and t is the same quotient on both sides.

**What it says about the sliver.** The sliver is what is left after all the rules: with the rules read to depth D (every ending of D binary digits that settles its numbers), the leftovers are the numbers whose trip to the tide takes more than D steps, like 27 (59 steps). Every odd start is a member r + 2^k · t of its pattern's binary class, and its tide is the member ℓ + 3^u · t of the matching ternary class, with the same t. For a leftover, k > D, so t < n / 2^(D+1): the leftovers are the earliest members of their classes, and every leftover below 2^(D+1) has t = 0, so the start is its own binary ending and the tide is its own ternary ending (below 3^u). Measured below 3,000,000: at depth 16, 78,303 of the 96,771 leftovers have t = 0 and the rest have t at most 11; at depth 20, 74,690 of 78,155 have t = 0 and the rest t = 1. Over all odd starts below 3,000,000: start < 2^k exactly when tide < 3^u (79,092 with t = 0, 1,420,907 with t ≥ 1, none mixed).

**Why the leftovers look patternless.** For a later member (t ≥ 1) the class relates it to a smaller number, the ending r, which makes the same trip. For a t = 0 member there is nothing smaller in its class: the rule for its pattern is the number itself, on both sides. So a leftover like 27 is not covered by any class rule that refers to a smaller start; the only thing that can settle it is its own whole trip.

**Why the negative numbers decide it.** The bound ℓ < 3^u, the only part not given by the carry law, comes from the negative member of the class landing below zero: the same negative side that builds the sliver's shadows (section 31) also caps the sliver's tides.

**Backward.** From a tide L and a pattern, the start is r + 2^k · floor(L / 3^u), so the sliver starts are exactly the ones reached backward from a tide below 3^u. Going backward from the smallest member of each ternary tide class gives each sliver number once.

## 43. Bridge out: a runaway's tree cannot be forced to meet 1's tree by branching (Nov 29)

Label: **proved** (the two facts below); the example is checked by `scripts/collatz/pretend_runaway.py`. Recorded as a path tried and dropped, so it is not tried again.

**The idea.** A runaway would return to the hub 6n−2 after every odd step, and every return brings new backward links (ladder, run entry, branch entry). So a runaway would drag behind it a whole tree of runaways, growing without end, and perhaps it would have to run into the tree that grows back from 1. The two trees can never share a number (every number has exactly one path forward), so a forced meeting would rule runaways out.

**Why it fails: branching never forces a meeting.**
1. *Backward search cannot find a link.* Every number in a tree's backward growth reaches the tree's root by its one forward path, so it cannot also reach 1 by another route. Going up the hubs only ever adds more of the same tree, however large it gets. Two trees can only be joined at the forward end of a path.
2. *Size does not help.* The inverse-tree bounds (Krasikov and Lagarias, at least x^0.84 numbers below x reach a given target) hold for every target not divisible by 3, so a runaway's tree would be at least that large too, and two trees of that size fit side by side among the x numbers below x. On the negative numbers the same hub rules hold (−1 goes to −2 = 6·(−1) + 4) and there are three separate trees, behind the cycles −1, −5 and −17, each branching at every hub forever and never meeting. Any argument that uses only the hub rules would also merge those, which is false.

**The example (measured).** Pretend 27's path, from 27 up to 9,232 and down to 46 (96 values, 42 of them hub values), is a runaway, never using the step 46 → 23. Up to 1,000,000: 434,192 numbers (43.4%, including 72,376 hub values) have paths joining that stretch, 565,808 reach 1 without touching it, and none is in both. The pretend runaway's tree takes almost half the number line and still never touches the rest; the only connection is the step left out, 46 → 23, at the forward end. (27 itself, a multiple of 3, has no odd way in: the tree into 27 alone is just 27, 54, 108, …; the branching all comes from the hubs on its path.)

**What a rule would need.** Something about where a single forward path must go, and something true of positive numbers but false of negative ones: the sign of the +1s (section 39) or the binary digits running out on the left (section 31). This agrees with section 42: a leftover like 27 can only be settled by its own trip.

## 44. Pioneer climbs, and a map of the problem (Nov 29)

### Pioneer climbs never share a value (proved)

Take two pioneers and each one's climb, from the pioneer up to its highest odd value. Suppose one pioneer's path touched the other's climb before reaching its own highest point. From there it follows the other's path, whose highest point is the other's peak, so it would top out there too: both in one mountain, and only the smaller can be its pioneer. So paths of pioneers meet only after one of them has passed its own peak, at a value that lies on one climb and on the other's descent, never on both climbs. Checked by `scripts/collatz/pioneer_climbs.py`: no shared climb value among the 21,736 pioneers below 200,000. In Lean: `pioneer_peaks` in node `CollatzLaws` (section 52).

**How trips to the tide intermingle (measured, pioneers below 200,000).** On the way down, a pioneer often lands on another pioneer's climb, rides it to that peak, comes down, and so on until it drops below its start. 13,240 reach their tide without crossing another climb; 7,222 cross one, 1,026 two, 206 three, 35 four, 6 five, 1 six; 1,406 cross the climb of a larger pioneer (counts are a floor, since only climbs of pioneers below 200,000 were known). Example: 35,655 climbs to 13,721,237, lands on the climb of 110,143 (larger) to 836,405, then on 52,275's climb to 78,413, and comes down to its tide 29,405, which is also 52,275's tide and the top of 19,603's climb.

**Exact consequences.** (1) After a pioneer's peak every later odd value is below it, so the peaks of the climbs a trip rides strictly decrease. (2) Unlocking is not in order of size: a pioneer riding a larger pioneer's climb reaches its tide only after that larger pioneer has passed its own. (3) Unlocking is in order of peak height: every number whose path has a highest point is settled by the mountains below it, from many tides at once. A runaway has no highest point, belongs to no mountain, and can never touch any pioneer's climb.

**27's mountain against the 43% of section 43.** 27's own mountain (highest odd value 3,077) has 1,578 members, all below 9,232. The 434,192 numbers up to 1,000,000 touching 27's stretch are mostly other mountains landing on it: 394,059 onto its climb, 40,133 onto its descent.

### A map of the problem

**What the conjecture needs.** No cycle besides 1 → 4 → 2 → 1, and no runaway. Together: every number above 2 drops below itself (finite stopping time); everything in these notes is a restatement of that.

**The important numbers.**
- Pioneers and leftovers: the only numbers that need an argument of their own; every other number is settled through a smaller one (the soundness test, section 4). Leftovers are the first members of their own trips (section 42).
- The near-misses between powers of 2 and 3 (3^u just below 2^k): the gap 2^k − 3^u appears in every exact formula here, the cycle equation, the finite-block law (section 40), the tide difference (section 41) and the Terras certificate (section 39).
- The negative cycles −1, −5, −17: the only slow ways to keep climbing (section 31).
- The climbs of 7 and 27: they carry every known paradoxical trip (section 40).
Mountain tops and declines organize the numbers with a peak, which are settled once the pioneers are.

**Doors closed (bridge out).**
1. Backward branching (section 43).
2. Counting and density: both trees at least x^0.84, room for both; Tao's "almost all" is not "all" (sections 10, 43).
3. Finite endings: no rule reading only the last digits closes the sliver (sections 31, 34).
4. Scores built from finitely many digits (section 15).
5. Base-6 endings: bases 2 and 3 meet only through size (section 36).
6. "Reached by halving" (the soundness test, section 4).
7. A local wall between ternary and binary agreement after a shadow breaks: both can be large at once (section 45).
8. Endings forbidding back-to-back long runs: by the Chinese remainder theorem every sequence of run lengths is taken by some number (section 46).
9. Creases and clocks as a lever: exact whole-digit accounting in both bases, but it restates the 3^u against 2^k balance (sections 47, 48).
10. Fair games: the fair block holds exactly at every depth, but it fixes block totals, not single paths, and holds for the 2-adic map with its endless negative cycles (sections 10, 51).
11. Pushing the small-cycle method further: it reaches cycles up to 2.71 times the binary length of their largest member, which is Belaga's 2003 bound (section 50).

**Doors open.**
1. Cycles, a known Diophantine road: a cycle needs start = offset ÷ (2^K − 3^U), so what has to be proved is a strong enough lower bound on the gap 2^K − 3^U against the offset. Baker's theory gives part of it (`PowerGap`, `terras_needs_long_trip`): cycles must be very long, not yet impossible. Proved here along this road: no small positive cycles (section 50, Lean `no_small_cycles`, conditional on Ellison's bound; the statement also follows from Belaga 2003). The road is well trodden (Belaga, Eliahou, Simons–de Weger, Hercher); further progress needs heavier machinery than these notes have.
2. Terras and paradoxes, tied to door 1: no third climb beyond 7's and 27's may carry a start back above itself. A failure needs a trip at least a fixed power of the number long (section 39); missing is a reason trips to the tide stay short, or a gap bound strong enough for long ones.
3. Runaways, wide open: a rule about one forward path using something true of positive numbers and false of negative ones (digits ending in zeros so every shadow breaks off; the +1s only pushing up). Known directions: Lagarias's periodicity conjecture, Furstenberg's ×2 ×3 rigidity, Senge–Straus and Stewart ("two miracles cannot happen at once"). None has been turned into a proof by anyone. Narrowed here (sections 45–49): every shadow of a positive number is finite and converts binary agreement into ternary agreement; a path is a chain of run equations whose cofactors are pinned from both sides; designed order dies by a logarithm per level (the run-length budget, proved), and the 2-adic Baker bound caps the run that follows when the cofactor is small. What is left is exactly the cofactors carrying excess bits, the digits the multiplications by 3 manufacture, where no pointwise tool reaches (Tao's method, Kari's and Stérin–Woods's automata all stop at "almost all" there).

**How cornered (updated Nov 30, after sections 45–51).** In the same corner as the field, with sharper walls: every path tried reduces either to control of 2^k against 3^u (cycles, paradoxes) or to a forward argument about one path (runaways). The shadow route of the earlier version of this paragraph has been followed through (sections 45–49) and ends at the manufactured digits. The fair-game route ends at section 51. Every hook from the hub picture, the mountains and pioneers, the tide, the creases and clocks, the recursion and the fair block has been pulled to the same place: a law about the digits that multiplying by 3 manufactures, valid for one path, which nobody has. The exact laws found along the way are worth keeping (the same-quotient law, disjoint pioneer climbs and run periodicity are in Lean, node `CollatzLaws`, section 52); the runaway door itself is where these notes stop.

## 45. Breaking the shadows, and the run chain (Nov 29)

Labels as marked. Scripts: `scripts/collatz/shadow_breaks.py` (about 20 s) and `scripts/collatz/run_chain.py` (a few seconds). Uses the one-digit step (odd x to (3x + 1)/2, even x to x/2), in which the cycles are −1; −5, −7, −10; and the eleven-step cycle of −17. The shadow idea itself is the standard 2-adic picture (Terras; Lagarias's 2-adic extension): numbers agreeing in their last binary digits take the same steps, so positive numbers close to a negative cycle copy it for a while. Section 31 named it.

**1. Every shadow of a positive number is finite (proved; checked for every number below 200,000 against every member of the three cycles).** A number follows a cycle member's steps for exactly as many steps as the binary digits in which they agree, the 2-adic valuation of their difference, and then takes the opposite step. A positive number is never equal to a negative one, so the agreement is at most the number of binary digits of (number + size of the member). So one shadow lifts a number at most to the power 1.585 of where it started (−1), 1.057 (−5) or 1.009 (−17). No single shadow carries a number away; a runaway would need endlessly many.

**2. The conversion law (proved; checked below 100,000).** If the number minus the cycle member is 2^d times an odd m, then after the d steps of the shadow, the number minus the cycle's new member is 3^(odd steps) times the same m. Binary agreement is spent and turned into ternary agreement; at the break the number is close to the cycle in base 3 and differs from it in its last binary digit. This is the peak signature of section 26, for all three cycles.

**3. No local wall between a ternary and a binary agreement (measured; bridge out).** The hope was that right after a break, being close to a cycle in base 3, the number could not also be close to a cycle in many binary digits, so long shadows could not follow each other. Along every path to the tide from odd starts below 1,000,000, both agreements are sometimes large at the same step: 13,031 (on the path of 703 and others) agrees with negative-cycle members in 8 binary and 8 ternary digits at once; cases thin out quickly (the largest seen is 13 and 13) but there is no wall. A "two miracles" law would have to come from size, as section 36 found, not from low digits.

**4. The run chain (proved; checked on every run link along every path from odd starts below 20,000, 153,005 links).** Split a path into runs of the shadow of −1. An odd x with x + 1 = 2^d · m (m odd) climbs d odd steps to 3^d · m − 1, then halves h times to the next odd number x′, with x′ + 1 = 2^(d′) · m′. Then:
- **The run equation:** 2^(h + d′) · m′ = 3^d · m + 2^h − 1.
- **The drop is read from m:** there are at least two halvings exactly when m leaves remainder 1 (d even) or 3 (d odd) on division by 4.
- **The next m on division by 3:** m′ is a multiple of 3 when h is even; when h is odd, m′ leaves remainder 1 if d′ is odd and 2 if d′ is even. (The base-3 law of section 35, in run form.)
- **A run fixes the next m's last ternary digits:** the last d base-3 digits of m′ are fixed by h and d′ alone, whatever m was: m′ ≡ (2^h − 1) / 2^(h + d′) modulo 3^d. A long run hands the next run a rigid ternary ending of the same length.

Proofs: the run equation is the arithmetic of the climb and the drop; the other three read it modulo 4, 3 and 3^d.

The runs of 27 (x, run length d, cofactor m, halvings h): 27 (2, 7, 1), 31 (5, 1, 1), 121 (1, 61, 1), 91 (2, 23, 1), 103 (3, 13, 1), 175 (4, 11, 1), 445 (1, 223, 2), 167 (3, 21, 1), 283 (2, 71, 1), 319 (6, 5, 2), 911 (4, 57, 3), 577 (1, 289, 1), …

**What a runaway would be, in these terms.** An endless chain of run equations with overall growth, in which every long run forces the next cofactor's ternary ending while the next run's length is read from that cofactor's binary ending. Both endings are exact; what is not yet known is a law tying them through the size of m.

## 46. Back-to-back runs: each cofactor is pinned from both sides (Nov 29)

Labels as marked; script `scripts/collatz/pinned_cofactors.py` (a few seconds). Notation of section 45: an odd number 2^d · m − 1 runs d odd steps, halves h times, and the next odd number has run length d′; the run before m had length d_prev and was followed by h_prev halvings.

**Double pinning (proved; checked on all 142,991 inner run links of paths from odd starts below 20,000).** Read the run equation of section 45 both ways:
- the last h + d′ binary digits of m are fixed by d and h: m ≡ (1 − 2^h) / 3^d modulo 2^(h + d′) (the run after m decides m's binary ending);
- the last d_prev ternary digits of m are fixed by h_prev and d: m ≡ (2^(h_prev) − 1) / 2^(h_prev + d) modulo 3^(d_prev) (the run before m decides m's ternary ending).
So m is pinned modulo its window 2^(h + d′) · 3^(d_prev), and whenever m is below its window it is completely determined by the five run numbers around it. 80,886 of the 142,991 links are of that kind.

**Back-to-back long runs are never forbidden locally.** Two long runs in a row only fix m's two endings; by the Chinese remainder theorem some number always has both, so any sequence of run lengths and halvings is taken by some number (the existence half of Terras's Theorem 1.2, Lean `shape_realized`). An obstruction to long runs following each other has to involve the size of m, not its endings.

**Free information along a path (measured).** Call log2(m) minus log2 of the window the excess bits of a link: positive when m carries information beyond the run numbers around it. 27's path is almost entirely pinned: 13 of its 15 inner links have m below the window, so its long climb is dictated by its run lengths alone. Larger slow numbers carry excess: 626,331 has 64 of its 76 inner links above the window, up to 23.7 excess bits, which shrink as it comes down; once it joins 27's path its links are pinned again.

**In these terms.** A path is steered by its run numbers wherever its cofactors are pinned, and by the excess bits of m elsewhere. A runaway would have to keep producing long runs either from excess bits that never run out or from pinned stretches whose run lengths keep growing. Which of these, if either, can last is the open question restated; no law tying the excess bits to the run lengths is known yet.

## 47. Creases: whole-digit rules in base 2 and base 3, the two clocks, and the order budget (Nov 29)

Labels as marked. Scripts: `scripts/collatz/crease_laws.py`, `scripts/collatz/push_transitions.py`, `scripts/collatz/order_budget.py`. One-digit step throughout (odd x to (3x + 1)/2, even x to x/2). Digits are counted whole: no step adds a fraction of a digit.

**Whole-digit rules (proved; checked for every number below 2,000,000).**
- *Base 2.* A halving always removes exactly one binary digit. An odd step adds one binary digit or none: one exactly when x is at least (2^(L+1) − 1)/3 (L its binary length), that is, when x lies in the upper two thirds of the range 2^(L−1) to 2^L (leading binary digits at least 1010…, the binary form of 2/3); none when it lies in the lower third.
- *Base 3.* An odd step adds one ternary digit or none: tripling always adds exactly one, and the halving inside the step takes it back exactly when the leading ternary digit is 1; so one is added exactly when the leading ternary digit is 2. A halving removes one ternary digit or none: one exactly when the leading ternary digit is 1.
- So each base has one clean crease and one push-or-not, on opposite operations: in base 2 the halving is clean and the odd step decides; in base 3 the tripling is clean and every halving decides. Every push-or-not is decided by where the number sits inside its current power, that is, by its leading digits, while which step comes is decided by its last binary digit.
- Per step (binary change, ternary change): an odd step gives (+1, +1), (+1, 0), (0, +1) or (0, 0); a halving gives (−1, −1) or (−1, 0). All six occur.

**Over a trip, exactly.** Binary digits at the end = at the start + (odd steps taken from the upper two thirds) − (halvings). Ternary digits at the end = at the start + (odd steps with leading ternary digit 2) − (halvings with leading ternary digit 1).

**Over a run (proved; checked for every odd m up to 4,000 and runs up to 39).** A run of d odd steps from 2^d · m − 1 (m odd, above 1) adds exactly floor(d · log2 3 + f) − d binary digits, where f is the fractional part of log2 m, that is, where m sits between two powers of 2. The run begins with exactly d trailing binary 1s and ends (at 3^d · m − 1) with at least d trailing ternary 2s (section 26's peak signature).

**The two clocks.** Call a number's place inside its current power of 2 its binary clock, and inside its current power of 3 its ternary clock.
- The binary clock moves only on odd steps; a halving leaves it exactly where it was. Across runs: the fractional part of log2 m′ is that of log2 m + d · log2 3 + log2(1 + (2^h − 1)/(3^d · m)), exactly (the last term is the push of the +1s, always upward; checked on every link from odd starts below 200,000).
- The ternary clock moves the same amount on every step, odd or halving: tripling-and-halving and halving alone shift it by the same amount, because 3/2 and 1/2 differ by a factor of 3. So the places where ternary digits are gained or kept are set by the start and the number of steps, not by which steps are taken, up to the upward push of the +1s (exactly: by the clock of x + s, s the offset's share of section 39). Without that push, the clock of the start alone predicts the wrap at 95.5% of the 8,043,685 steps of all paths from odd starts below 200,000; the rest are the +1s pushing a wrap earlier.

**Exact transition laws (proved; checked on every step of every path from odd starts below 200,000).**
1. *No two ternary wraps in a row.* A step that gains a ternary digit (odd step) or keeps one (halving) leaves the number with leading ternary digit 1, so the next step gains none (odd) or loses one (halving).
2. *No two binary non-pushes in a row among odd steps,* even with halvings between them: a non-push leaves the binary clock in its upper part, and halvings do not move it, so the next odd step pushes.
Every forbidden transition in the table of `push_transitions.py` is one of these two.

**The order budget (measured).** Every step reads one binary digit, and the step at time t depends only on the last t digits (carries move only upward). So a number with B digits fixes its first B steps, in any pattern (a run of up to B, from 2^B − 1), and over all endings every pattern occurs exactly once: the system neither creates nor destroys supplied order. After step B the steps read digits made by the multiplications by 3. The longest run of odd steps starting after step B, over every odd number with B digits:

| B | 5 | 9 | 11 | 13 | 17 | 19 | 21 |
|---|---|---|---|---|---|---|---|
| longest run made later | 6 (27) | 8 (447) | 11 (1,915) | 13 (4,255) | 15 (121,083) | 19 (459,759) | 19 (1,089,799) |

The arithmetic remakes order on about the scale of the number's own length, not beyond it in this range.

**In these terms.** The number is steered from both ends: the last binary digit picks the step, the leading digits decide every whole-digit gain or loss. The ternary clock is blind to the choices; the binary clock ticks only when an odd step is chosen. A runaway needs the binary pushes on odd steps to outnumber the halvings forever, which in whole digits is the 3^u against 2^k balance, now with the exact place of every digit gained or lost.

## 48. The ternary race in whole digits: drops, runs and links (Nov 29)

Labels as marked. Scripts: `scripts/collatz/wrap_shifts.py`, `scripts/collatz/ternary_zones.py`, `scripts/collatz/ternary_links.py`. One-digit step; "zone Z" means the number's leading ternary digit is 2, "zone L" that it is 1.

**Where the +1s move a ternary wrap (measured).** Of the 4.5% of steps where the start's ternary clock alone mispredicts a wrap (section 47), almost all come after the tide, on the way down to 1. Before the tide, over every trip from odd starts below 200,000, only 50 steps differ, all on small numbers (mostly 128 to 511): the push of the +1s compared with the number is about (odd steps so far ÷ 3) ÷ the number. Each is a one-step shift (a wrap one step early, and the expected wrap at the next step missing). The ternary digit count at the tide differs from the clock's prediction only for 251, 283, 303 and 319, one extra digit each, toward growth; 243 and 59,049 (powers of 3) are rounding artifacts of the check. The +1s only push up, so they can make a wrap come early and never late: at most one step of timing and one digit, always on the side of growth.

**The ternary bookkeeping per step (proved).** Ternary digits are gained only by odd steps in zone Z and lost only by halvings in zone L; odd steps in L and halvings in Z change nothing. Zone Z never comes on two steps in a row (section 47).

**How halvings fall (measured, every step of every trip to the tide from odd starts below 1,000,000, 2,984,856 steps).** Halvings are 41.7% of steps (these trips are the climbing stretches). Zone Z is 36.6% of steps. A step is a halving with chance 40.3% in L and 44.0% in Z, so halvings do not seek out the losing zone; most halvings (61%) fall in L only because L is most of the steps. Gains (odd steps in Z) 611,609 against losses (halvings in L) 763,094. On numbers with 20 or more binary digits: halvings 44.6% of steps, Z 31.7%, gains 344,014 against losses 621,083.

**A drop (proved; checked for every even number below 400,000).** h halvings from y cost exactly ⌈h · log3 2 − p⌉ ternary digits, p being y's place inside its power of 3 (no +1s on the way down, so this is exact). Two possible costs per drop length: h = 1 costs 0 or 1 (1 when the leading ternary digit is 1); h = 2 or 3 costs 1 or 2; h = 4 costs 2 or 3; h = 5 or 6 costs 3 or 4. The binary cost is always exactly h.

**A run (proved; checked for every odd m up to 6,000, runs up to 29).** d odd steps from 2^d · m − 1 gain exactly d − ⌊q + d · log3 2⌋ ternary digits, q being m's place inside its power of 3 (m not a power of 3). Two possible gains per run length.

**A link, run then drop (proved; checked on all 261,048 links of trips to the tide from odd starts below 300,000).** The ternary digit count changes by one of the two whole numbers on either side of d − (d + h) · log3 2; m's place on the ternary clock picks which.

| | h=1 | h=2 | h=3 | h=4 | h=5 | h=6 |
|---|---|---|---|---|---|---|
| d=1 | −1 or 0 | −1 or 0 | −2 or −1 | −3 or −2 | −3 or −2 | −4 or −3 |
| d=2 | 0 or +1 | −1 or 0 | −2 or −1 | −2 or −1 | −3 or −2 | −4 or −3 |
| d=3 | 0 or +1 | −1 or 0 | −1 or 0 | −2 or −1 | −3 or −2 | −3 or −2 |
| d=4 | 0 or +1 | 0 or +1 | −1 or 0 | −2 or −1 | −2 or −1 | −3 or −2 |
| d=5 | +1 or +2 | 0 or +1 | −1 or 0 | −1 or 0 | −2 or −1 | −2 or −1 |
| d=6 | +1 or +2 | 0 or +1 | 0 or +1 | −1 or 0 | −1 or 0 | −2 or −1 |
| d=7 | +1 or +2 | +1 or +2 | 0 or +1 | 0 or +1 | −1 or 0 | −2 or −1 |
| d=8 | +2 or +3 | +1 or +2 | +1 or +2 | 0 or +1 | −1 or 0 | −1 or 0 |

**When the sign is forced (proved).** A link always loses a ternary digit when 2^(d+h) is above 3^(d+1) (for example run 2, drop 3: 32 against 27), and always gains one when 3^(d−1) is above 2^(d+h) (run 5, drop 1: 81 against 64). Otherwise the clock decides between 0 and one digit. On the 261,048 links: 56,016 forced losses, 9,383 forced gains, 195,649 decided by the clock.

**In these terms.** A path is a sequence of links; the run and drop lengths come from the bottom binary digits, and the choice within each link's pair of outcomes from the top ternary digit. A runaway needs links in which 3 to the run length beats 2 to the run plus the drop, often enough, forever: the 3-against-2 comparison one link at a time, in whole digits, with the clock choosing only between two neighbours.

## 49. The recursion after a run: what a run length can steer (Nov 29)

Labels as marked. Scripts: `scripts/collatz/pinned_stretches.py`, `scripts/collatz/run_periodicity.py`, `scripts/collatz/run_budget.py`. Notation of sections 45 and 46: a run of length d from 2^d · m − 1 reaches its top 3^d · m − 1.

**Pinned stretches do not carry climbs (measured, paths from odd starts below 1,000,000).** The longest stretches of consecutive pinned links have 15 or 16 links and all lie on the way down. The biggest rises inside a pinned stretch each come from one long run of a tiny cofactor (524,287 = 2^19 − 1 rises 1,108-fold). Right after such a run the new cofactor is about 3^d: fixed entirely by the run numbers, but large against the windows of the following links, which are then not pinned. So the excess bits of section 46 are made by the runs themselves, as their base-3 record; pinned and excess are one recursion, not two sources of freedom.

**What follows a run is periodic in the run length (proved; 5,046 checks with m = 1, 5, 7, 11, 13, 17, one to three follow-up links, periods up to 2^13).** Fix the cofactor m. The steps after the top read the top's last binary digits, the top is 3^d · m − 1, and powers of 3 repeat modulo 2^j with period 2^(j−2). So if the links that follow the run use T steps, every run length agreeing with d modulo 2^(T−1) is followed by the same links. In Lean: `three_pow_period` and `run_periodic` in node `CollatzLaws` (section 52).

**The run-length budget (proved; counts checked for m = 1, 5, 7, 13, 27 and S = 3 to 14).** Fix the cofactor m and a number of steps S (at least 3).
1. The S steps after the top depend only on d modulo 2^(S−2).
2. As d runs through one period, those S steps run through exactly 2^(S−2) patterns, each exactly once: half of the 2^(S−1) patterns that begin with a halving. The half that can occur is fixed by one condition modulo 8, (top + 1) leaving the remainder of m or of 3m on division by 8, because the powers of 3 modulo 2^S are exactly the odd remainders 1 and 3 on division by 8. Every other continuation occurs for exactly one run length in each period.
3. Hence designed order costs exponentially: to prescribe the next S steps after a run, the run length must lie in one class modulo 2^(S−2), so half of all allowed prescriptions need a run of length at least 2^(S−3). Read the other way, a run of length d can be chosen to steer at most about log2 d + 2 following steps.
4. Exact shares over one full period (m = 1, all 2^22 run lengths of a period at S = 24): the next run after the drop has length 1 for 3/4 of run lengths and length L for exactly 1/2^(L+1) of them for L = 2, 3, …, 13.

**The recursion, level by level.** A number with B binary digits steers its first B steps, for example a run of length up to B. That run's length steers, by item 3, at most about log2 B + 2 following steps; a run produced there steers about log2 of its own length; and so on. Designed order shrinks by a logarithm at each level. So a runaway cannot be built from order handed down the recursion: it would need the arithmetic to manufacture fresh long runs again and again, and the order budget of section 47 measured that the arithmetic makes runs only on the scale of the number's own length. Whether manufactured runs can keep up for ever is what is left.

## 50. Small positive cycles: Stérin–Woods Open Problem 3.2, an explicit proof (Nov 29–30)

Label: **proved** (on paper below; Ellison's 1971 inequality used as an outside result); checked independently by a separate reviewer who rederived every step and ran its own computations (scripts in `scripts/collatz/small_cycles/`). In Lean as the node `SmallCycles` (`no_small_cycles`, built clean with the standard axioms, conditional on the named hypothesis `EllisonWeak`, Ellison's bound weakened to 10^x · (2^x − 3^y) > 18^x). Not yet communicated to anyone.

**The problem.** Stérin and Woods, "The Collatz process embeds a base conversion algorithm" (arXiv 2007.06979, v4 2022), use the one-digit step T (x/2 for even x, (3x + 1)/2 for odd x). Definition 29: x generates a small positive Collatz cycle if x = T^m(x) with 0 < m ≤ ⌈log2 x⌉ (any element of the cycle, not only its minimum). Open Problem 3.2: there are no small positive Collatz cycles besides (2, 1, 2, 1, …). They note it seems challenging and tie it to their open lower-rectangle prediction problem.

**Theorem.** Read literally (with ⌈log2 x⌉), no positive x generates a small positive cycle; even 2 does not (⌈log2 2⌉ = 1 and T(2) = 1). Read with the bit length of x in place of ⌈log2 x⌉ (which matches their "besides (2, 1)" and their remark "except for x = 2"), the only one is x = 2 with m = 2.

**Proof.**
1. m ≤ ⌈log2 x⌉ gives x > 2^(m−1) (bit-length reading: x ≥ 2^(m−1)).
2. Let u be the number of odd steps among the m steps (u = 0 is impossible). Then 2^m · T^m(x) = 3^u · x + offset, the offset being the sum over the odd steps of 3^(odd steps after it) × 2^(steps before it). A cycle gives x = offset / (2^m − 3^u), so 2^m > 3^u.
3. The offset is at most 2^(m−u) · (3^u − 2^u), for every pattern of steps: the i-th odd step has at most m − u + i − 1 steps before it, with equality exactly when all odd steps come last (Rozier and Terracol's Theorem 2.4 is the same bound).
4. So 2^(m−1) · (2^m − 3^u) < 2^(m−u) · (3^u − 2^u) (the sharp form; non-strict for the bit-length reading), and in particular 2^m − 3^u < 2^(1−u) · 3^u.
5. If m is past the least m with 2^m > 3^u, then 2^m − 3^u > 3^u, which contradicts step 4 for every u ≥ 1. So m is the least such m, at most 1.585 u + 1. (At u = 1 the weakened form of step 4 does not exclude m = 2 by itself; the sharp form, 2^m − 3 < 1, does, and the finite check covers it too.)
6. Ellison (1971): |2^x − 3^y| > 2^x · e^(−x/10) for every x ≥ 12 except x = 13, 14, 16, 19, 27, and all y; unconditional and effective (Baker's method, a direct check for x ≤ 300, continued fractions beyond). With step 4 this gives e^(−m/10) < 2^(1−u), so m > 10 (u − 1) ln 2, about 6.93 (u − 1), which contradicts m ≤ 1.585 u + 1 for every u ≥ 2.
7. What is left (m below 12, or m one of Ellison's exceptions; of these only 13, 16 and 27 occur as the least m, at u = 8, 10, 17) has u ≤ 17 and is checked exactly: over u = 1 to 5,000 the sharp inequality passes only at (u, m) = (5, 8) (strict) and also (1, 2) (non-strict); their windows are x = 129, which is not a cycle, and x = 2, a cycle only under the bit-length reading.

**Independent checks (by the reviewer).** The definition and the open problem confirmed word for word in the paper; Ellison's statement confirmed in his own paper (numdam) and in Waldschmidt's survey (arXiv 0908.4031); the step formula checked on 20,000 random cases; the offset bound checked over every pattern of up to 16 steps; every pattern of up to 27 steps solved for x and checked (the only positive integer periodic points are 1 and 2); brute force over every x from 1 to 1,000,000,000 and every allowed m: no small cycle under the ceiling reading, only x = 2, m = 2 under the bit-length reading.

**Status and framing (corrected Nov 30).** The result follows from known work. Belaga (Acta Arithmetica 106 (2003), 197–206, "Effective polynomial upper bounds to perigees and numbers of (3x+d)-cycles of a given oddlength") bounds the largest element of any cycle with k odd steps by d · k^(c₀) · (3/2)^k, with c₀ = 32, using linear forms in logarithms. For d = 1, comparing that with 2^(m−1) < x leaves only cycles with at most about 260 odd steps, which the exact check here covers. So Open Problem 3.2 was answerable from Belaga's 2003 bound; Stérin and Woods appear not to have noticed. What this section adds is an explicit, short proof that needs only Ellison's explicit 1971 inequality (no Baker constants), checked independently and machine-checked in Lean (node `SmallCycles`). It concerns cycles, not runaways.

**How far the method goes.** The same comparison rules out every cycle whose length is at most c times the binary length of its largest member: for c up to about 1.948 with Ellison's bound, and for every c below 1 ÷ (1 − log3 2) = 2.7095 with any lower bound on the gap between 2^m and 3^u that shrinks only polynomially (Baker type, for example Rhin's). 2.7095 is the natural limit, because the +1s lift a cycle at most as much as they do when all the odd steps come last, which caps the largest member near 2^(0.369 m). This too is Belaga's bound in other words, so pushing it further is not new.

## 51. The fair block at every depth, and the bridge out (Nov 30)

Label: the identity is **proved** (below) and checked by `scripts/collatz/fair_block_depth.py`; its use against runaways is a **bridge out**. This closes the fair-game path of section 10.

**Fair block at depth k (proved).** Take any block of 4^k consecutive hub indices starting at a multiple of 4^k. After k hub steps the indices add up to exactly the original total plus a constant D_k that is the same for every block. D_1 = −1 is `fair_block`; then D_2 = −3, D_3 = −26, D_4 = 257, D_5 = 1,500, D_6 = −2,816, D_7 = −172,813, D_8 = −1,257,717 (checked on up to 200 blocks for each small k, including blocks starting at 1000 · 4^6 and 123456 · 4^6).

**Proof.** The k hub steps from n read at most 2k binary digits of n (an even index uses one digit, an odd one two), so every index n + 4^k · t takes the same k loops as n, and k hub steps act on it as a fixed slope times it plus a fixed constant: hubIter^k(n + 4^k · t) = hubIter^k(n) + P(n) · 4^k · t, where P(n) is the product of the loop multipliers (3/2, 3/4 or 1/4). Over one block, every pattern of loops that uses b digits occurs for exactly 4^k / 2^b of the indices, so the average slope is the product over the k steps of (1/2 · 3/2 + 1/4 · 3/4 + 1/4 · 1/4) = 1 exactly (checked: exactly 1 for k = 1 to 6). So moving the block up by a · 4^k adds a · 4^k · 4^k to the total both before and after, and the difference D_k = (sum over n below 4^k of hubIter^k(n) − n) never changes.

**Why it cannot rule out a runaway (bridge out).** The identity fixes block totals, not single indices: within any block one index can gain as much as the others lose, and nothing in the identity says which. The same exact fairness holds for the map on all 2-adic integers, where the negative cycles −5 and −17 climb forever (section 31), so a fairness argument alone would also exclude those, which is false. This is the exact form of the barrier noted in section 10 (Doob's inequality bounds the share of climbing starts by a power of 1/2, never by zero) and the reason fair-game arguments give "almost all" (Terras, Everett, Tao) and never "all". The identity itself is the standard measure-preserving property of the map on residue classes (Lagarias), stated here as an exact block identity with its constants.

**The fair-game path, complete.** Section 10 (the identity at depth 1, the heuristic), this section (the identity at every depth, proved, and why it cannot decide a single path). No further step along this path is open: anything decisive has to concern one path, which is where sections 42, 46 and 49 left the runaway question.

## 52. The exact laws in Lean, and the Collatz map (Nov 30)

Into Lean as node `CollatzLaws`, built clean on GitHub with the standard axioms only, resting on `CollatzHub`'s one-digit step `syr`, its odd-step count `tOdd`, the carry law `syr_carry` and the ending law `ending_decides`:

- `same_quotient` (section 42): for every start and every number of steps k, the number reached divided by 3 to the number of odd steps, rounded down, equals the start divided by 2^k, rounded down. The paper proof used the negative member of the class; the Lean proof reaches the same bound, that a number below 2^k lands below 3 to its odd steps, by induction on k from the carry law and the ending law, with no negative numbers needed. Stated for every start, not only for trips to the tide.
- `pioneer_peaks` (section 44): two pioneers whose climbs to their peaks share a value are the same number. A peak is defined directly (a value on the path at least every value on it), so the claim says nothing about whether every path has one.
- `three_pow_period` (section 49): 3^(2^(j+1)) leaves remainder 1 on division by 2^(j+3).
- `run_periodic` (section 49): after the top 3^d · m − 1 of a run, the first j + 3 steps take the same odd/even pattern for run lengths d and d + 2^(j+1). This is item 1 of the run-length budget; items 2 to 4 (each continuation exactly once per period) stay on paper.

**The Collatz map.** The Collatz work now has its own page on the site, [the Collatz map](https://golfbum71.github.io/RNS-Sieve-Network/collatz/), generated by `scripts/collatz_map.py` from `scripts/collatz/map.yaml`. It places every section of these notes, the four Collatz Lean nodes (`CollatzHub`, `TerrasStoppingTime`, `SmallCycles`, `CollatzLaws`) and every script under the part of the problem it serves: no other cycle, every number with a highest point, no runaway, and the groundwork. The bridge-out and open doors are read from section 44, so updating that section updates the map. The nodes also stay on the RNS wheel.


## 53. Joining a climb on the way up (Nov 28, added to the notes Dec 6)

Label: parts (1) and (2) **proved** (Lean: `predecessors_complete`, `ladder_entry`, `climb_ladder_dead`); the counts measured with `scripts/collatz/climb_joins.py` (every odd number below 300,000).

1. **Where a climb can be joined.** The odd points of a climb have one way in, the halving from their double, which is the climb itself. So another path can only join at an even point w = 3v + 1, and only from above: by halving down from 2w, which is reached from the ladder numbers 4v + 1, 16v + 5, 64v + 21, … (4^i · v + (4^i − 1)/3, dropping onto w with 2i halvings). All of them are larger than v; a smaller number joins only if its own path reaches one of them.
2. **After the first step the nearest ladder number is dead.** Every odd point of a climb after the start is 2^a · 3^k · m − 1 with k ≥ 1, so 4v + 1 is a multiple of 3: a placeholder, entered only from its own doubles. A smaller number can only join a later climb point through 16v + 5 or beyond, at least 16 times higher.
3. **What happens (measured).** Of the climbing numbers below 300,000 not already on a smaller path, 1,090 are joined by a smaller number during their climb: 1,068 at the first step (970 through 4v + 1, 98 through 16v + 5), 21 at the second step and 1 at the third (all through 16v + 5 or 64v + 21, never 4v + 1). Joining on the way up is a first-step event, and (2) is why.

As a settling rule: a climbing x whose first step 3x + 1 is reached from a smaller number is settled; whether that happens is the question of whether 4x + 1 (or 16x + 5, …) lies on a smaller number's path, one ladder step up.

## 54. The paradoxical trips through runs and drops (Dec 31)

Labels as marked. Scripts: `scripts/collatz/paradox_runs.py` (a few seconds) and `scripts/collatz/paradox_backward.py` (about a second). One-digit step throughout (odd x to (3x + 1)/2, even x to x/2). A trip of j steps with q odd steps from n is paradoxical when 3^q < 2^j and the number reached is at least n (section 40). Rozier and Terracol (Discrete Mathematics 349 (2026), 115167) list all 593 below about 2.8 × 10^19; 588 of them have more than 8 steps (the long trips), and 5 have 8 steps.

**What was already known.** Rozier and Terracol write the number reached as n × 3^q/2^j × the product of (1 + 1/(3x)) over the odd values x visited, and note that every trip in their table passes through 103 (through 11 when j = 8). They do not say why. Section 40 recorded that the long trips all run through 137, 206, 103, 155, 233 on the path of 27.

**The run push law (proved; checked on every run from odd starts below 200,000).** A run of i odd steps from an odd x that ends in at least i binary 1s lands exactly on

(3/2)^i × x × (1 + (1 − (2/3)^i) / x).

This is the run formula of section 2 written as a push: without the +1s the run would land on (3/2)^i × x, and the +1s lift it by the factor 1 + (1 − (2/3)^i)/x, about 1/x, closer to it the longer the run. Halvings add nothing. So a trip's whole push is a product over its runs, and the trip is paradoxical exactly when that product makes up the gap between 2^j and 3^q.

**The push sits at the bottom of a run (proved, same law).** A path that joins a run partway gets only what is left of it: the 13-run from 103 is worth 0.00683 joined at 103, 0.00358 joined at 155 and 0.00143 joined at 233; the run from 31 (length 5) is worth 0.02801 at 31 and 0.01707 at 47.

**The stretch is a run join (exact).** 91 + 1 = 2^2 × 23, so 91 → 137 → 206 is the run 2^2 · 23 − 1 → 3^2 · 23 − 1; 206 halves to 103; and 103 + 1 = 2^3 × 13, so 103 → 155 → 233 → 350 is the run 2^3 · 13 − 1 → 3^3 · 13 − 1, whose top ends in at least three ternary 2s (section 26). The five numbers are the tail of the 23-run and the start of the 13-run.

**Every long trip of up to 92 steps passes through the stretch (proved by a finite check that does not rely on Rozier and Terracol's search).** The smallest odd value m on a paradoxical trip satisfies (1 + 1/(3m))^q ≥ 2^j/3^q, since each +1 is worth at most that factor; over every (j, q) with 3^q < 2^j and j from 9 to 92 this gives m ≤ 1192. The trip's end lies on m's path and is at least its start, so the start is at most the highest value on the path of some odd m up to 1192, which is 125,252. Every start up to 125,252 was followed for 92 steps: the paradoxical trips of 9 to 92 steps are exactly the 588, and every one contains 137, 206, 103, 155, 233. Rozier and Terracol show there are none with 93 to 301,993 steps below 2.8 × 10^19, so within their range this covers all of them. Nothing here rules out a different stretch doing the same job for much longer trips far out.

**Why the stretch and not another (measured).** No single run carries a trip: the 13-run supplies 9% to 59% of what a trip needs (median 27%), and removing it breaks only 52 of the 588 trips (removing the run from 31 breaks 65). On average 84% of a trip's push comes from runs on 27's own path, and for 518 of the 588 those runs alone are enough. 27's path carries the densest string of small-cofactor runs below the bound: 27 (cofactor 7), 31 (cofactor 1, length 5), 91 (23), 103 (13), 175 (11), 167 (21), 319 (5, length 6), and so on. A paradoxical trip rides enough of that string from near its bottom. The near misses show the margin: 651 joins at 155 (halfway up the 13-run, missing the 23-run) and lands on 650, short by 1; 2313 joins at 206 (all of the 13-run, none of the 23-run) and lands on 2308, short by 5; the closest trip that never touches 27's path, from 14,879, lands on 14,762. This step holds by a small margin over a finite range, not by a law.

**Joining from above (exact).** Of the 588 long trips, 585 join 27's path by halving down from twice the joining point: at 47 from 94 (182 trips), 182 from 364 (134), 41 from 82 (117), 62 from 124 (87), 71 from 142 (21), 137 from 274 (16), 107 from 214 (12), 27 from 54 (7), 161 from 322 (7) and 242 from 484 (2); the other 3 start on the path (91, 121, 242). Section 53 is the reason: an odd point after the first step of a climb has one way in, the halving from its double.

**The backward rebuild (proved by a finite check).** Walking backward from every point of 27's path through the numbers off the path that reach it (2y always, and (2y − 1)/3 when that is a whole odd number), and testing every start up to 4616 against every later end on the path, gives exactly the same 588 trips as the forward search. A start up to 4616 never climbs above 4,076,810 before it joins the path, so that cap makes the walk complete. The 588 come from 213 different (joining point, descent pattern) pairs; each pair fixes the start exactly (section 41), within 2.4% of the joining point × 2^(steps)/3^(odd steps) of its descent. Split each trip at its joining point: the descent's bare drop (steps × log 2 minus odd steps × log 3) always exceeds the bare climb along 27's path that follows, by between 0.0115 and 0.0771, and the push of the descent's runs and the path's runs together makes up exactly that difference. This restates the paradox condition in two parts; what is new is that the parts are a descent from above and a ride along one fixed path.

## 55. Ladder remainders (Dec 31)

Label: **proved** (Lean: `ladder_remainders` in node `CollatzLaws`); checked by `scripts/collatz/ladder_remainders.py`.

**The ladder.** The numbers that reach a target by one odd step and a run of halvings form a ladder in which each rung is four times the one before, plus one (sections 5 and 53: v, 4v + 1, 16v + 5, 64v + 21, …). Above 7 it is 9, 37, 149, 597, 2389, 9557, …, the numbers that jump to 7 × 4^k.

**Every remainder once (proved).** Any 3^j consecutive rungs of the ladder x → 4x + 1 take every remainder on division by 3^j exactly once. Above 7, on division by 9: 0, 1, 5, 3, 4, 8, 6, 7, 2, then 0 again.

**Proof.** Three times a rung, plus one, is 4^i × (three times the start, plus one), and the second factor has no factor 3. So two rungs i apart share a remainder on division by 3^j exactly when 3^(j+1) divides 4^i − 1. By lifting the exponent, 4^i − 1 has exactly one more factor 3 than i has, so that happens exactly when 3^j divides i.

**Where it is used.** Applegate and Lagarias (Experimental Mathematics 4 (1995)) use these ladders and their remainders modulo powers of 3, and Mazur's 2026 proof that every target not divisible by 3 is reached by a positive share of all numbers chooses its seeds on the ladder above the target by the remainder they land on (the "Proof by Construction" video of 31 December 2026 explains this with the ladder above 7). The statement and the Lean proof here are this project's.
