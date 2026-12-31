# Collatz scripts (CollatzHub notes)

Python 3, standard library only. Run each from this folder, for example
`python3 exit_table.py`. They reproduce the measured results recorded in
[`docs/COLLATZ_NOTES.md`](../../docs/COLLATZ_NOTES.md); the proved results are
in the Lean node [`CollatzHub`](../../docs/nodes/CollatzHub.md).
The [Collatz map](https://golfbum71.github.io/RNS-Sieve-Network/collatz/) places every
script next to its notes section and Lean node; the grouping is in `map.yaml` here.

Every script works on the **hub map** on the index n of the hub value 6n − 2:
n → 3n/2 when n is even (the bad loop), (3n + 1)/4 when n leaves remainder 1
on division by 4, (n + 1)/4 when it leaves remainder 3.

| Script | What it reproduces | Notes section | Time |
|---|---|---|---|
| `collatz_link_sieve.py` | The linking sieve: open residue classes by depth, with the mod-3 rule (`--mod3`), coalescence (`--coalesce`) and exit pairing at every run exit (`--pair`) | 4 | 8–60 s at depth 20 |
| `exit_table.py` | The exit table mod 16, and the drop decided by run length and the odd part mod 4 | 3 | seconds |
| `glide_bits.py` | Climbs last far longer than the starting bits could dictate | 4 | about 1 min |
| `doubling_chain.py` | Pair merge points along one doubling chain do not meet quickly | 5 | seconds |
| `ladder_chunks.py` | Ladder chunks grown backward from 1: coverage by generation | 5 | 4 s (60 s with cap factor 4096) |
| `meet_middle.py` | Chunks backward plus the sieve's problem classes forward, and the null result of peak linking | 5 | 4 s |
| `climber_profile.py` | What the highest climbers have in common | 6 | about 25 s |
| `shared_peaks.py` | Family size against run length into the peak; families are backward trees below the peak | 6 | about 20 s |
| `funnels.py` | Funnel depth exponent for every peak below 2^18 and random peaks to 2^36 | 6 | under 1 s |
| `funnel_width_depth.py` | Depth against width over about 255,000 funnels | 6 | about 1 s |
| `mountain_slope.py` | Climbers per one-bit band below a peak (the halving slope) | 6 | under 1 s |
| `summit_composition.py` | Which loop each member takes, by band, and the share in exit pairs | 6 | under 1 s |
| `critical_branching.py` | Tree size proportional to room (exponent exactly 1); deepest member's tree | 7 | about 1 min |
| `ternary_residues.py` | The branching constant C is driven by base-3 digits, not base-2 | 7 | about 15 s |
| `exact_links.py` | Real trees against random models with and without the exact ladder cycle | 8 | about 20 s |
| `tail_hierarchy.py` | Real trees against models with 1 to 8 exact ternary digits (10,000 trees each) | 8 | about 70 s |
| `dip_law.py` | How far trees dip below their root: about 4 times rarer per bit | 9 | about 20 s |
| `climb_bound.py` | The fair game: climb shares against the 2^−d bound, worst peak exponents | 10 | a few minutes |
| `counting_formula_check.py` | The ladder-sum counting formula against brute force | 11 | seconds |
| `rising_tide.py` | The rising tide: already wet, dry, and mountain pioneers | 14 | about 1 min |
| `lyapunov_search.py` | Lyapunov scores with credits for factors of 2 and 3 | 15 | a few minutes |
| `sub_peaks.py` | Smaller peaks inside mountains: one per 4.5 members, and how they nest | 16 | about 1 min |
| `interval_owners.py` | Where the numbers between a run start and its peak belong | 17 | a few minutes |
| `pioneer_staircase.py` | The pioneer's staircase of new highs, and foothill sizes by depth | 17 | about 1 min |
| `mountain_favors.py` | How many later numbers link into each path, by the owner's climb | 17 | about 1 min |
| `pioneer_density.py` | Pioneers per doubling block, and how big pioneers thin out | 18 | a few minutes |
| `escape_cover.py` | Forced escape routes landing on 1's tree, by sieve depth | 20 | 20–60 s (`python3 escape_cover.py 26 20`) |
| `cover_height.py` | How high 1's tree must reach to cover every forced route | 20 | about 1 min |
| `tree_floor.py` | The worst-case floor on backward trees from the exact links | 21 | a few minutes |
| `engineered_vs_records.py` | Climb from a number's own digits against climb after they run out | 22 | seconds |
| `climber_digits.py` | Digit features of the top climbers against everyone | 22 | about 1 min |
| `dense_ones.py` | Engineered numbers with dense binary ones | 22 | about 1 min |
| `climb_loops.py` | How record climbs use the three loops | 23 | about 1 min |
| `staircase_steps.py` | Record peaks that are beaten again against final peaks, by ending | 24 | about 1 min |

Times are on a single core; random samples use fixed seeds, so reruns print
the same numbers.
| `block_of_ones.py` | Blocks of ones in the row number: the 9/8 hand-off and which block lengths settle their row (notes section 25) | 25 | about 10 s |
| `pioneer_markers.py` | Pioneer, peak and tide: the peak's ternary signature, second climbs by exit index on division by 16, and the tide's balance (notes section 26) | 26 | about 10 s |
| `one_drop.py` | One-drop mountains: for each climb length, the digits that make the first drop reach the tide, and their repeating period (notes section 27) | 27 | about 2 min |
| `mountain_types.py` | Mountain types: each trip to the tide as climb-and-drop blocks, its binary ending, and the quantized steps to the tide (notes section 28) | 28 | about 3 min |
| `shadows.py` | Shadows of the negative cycles: the hand-offs about -1, -5 and -17 and the sliver endings they explain (notes section 31) | 31 | about 10 s |
| `non_pioneer_ending.py` | No ending forces a pioneer: builds and checks a non-pioneer for random endings (notes section 34) | 34 | about 1 min |
| `base6_split.py` | Base 6 splits into base 2 (which chooses every move) and base 3 (which only records): checks the base-6 moves and the split (notes section 36) | 36 | about 30 s |
| `round_independence.py` | Do consecutive rounds stay up together more or less than chance? (notes section 37) | 37 | about 5 min |
| `terras_certificate.py` | A certificate for Terras's conjecture: every odd number the Lean condition certifies, and the three it does not (27, 47, 63) (notes section 39) | 39 | 1 s to 10^6, 80 s to 10^8 |
| `paradox_climbs.py` | Paradoxical sequences: the 593 trips up to 4614, starts and ends by remainder, the two climbs (paths of 7 and 27), the bad-loop runs on 27's path, and the finite-block law (notes section 40) | 40 | under 1 s |
| `tides_backward.py` | Working backward from the tide: odd starts of every tide up to a million by remainder on division by 3, the ternary classes of remainder-2 tides, and which odd-step counts add new classes (notes section 41) | 41 | about 10 s |
| `sliver_tides.py` | Sliver numbers and their tides: the same-quotient law floor(n/2^k) = floor(tide/3^u) and its proof through the negative member of the class (notes section 42) | 42 | about 15 s |
| `pretend_runaway.py` | Bridge out: 27's path treated as a pretend runaway; its tree takes 43% of the numbers up to a million and never meets 1's tree (notes section 43) | 43 | about 5 s |
| `pioneer_climbs.py` | Pioneer climbs never share a value, and how often a pioneer's descent lands on another pioneer's climb (notes section 44) | 44 | about 30 s |
| `shadow_breaks.py` | Shadows of the negative cycles: finite lifetime, the conversion law, and binary against ternary agreement along paths to the tide (notes section 45) | 45 | about 20 s |
| `run_chain.py` | The run chain: the run equation and the rules for the odd cofactors m (mod 4, mod 3, last ternary digits), and the runs of 27 (notes section 45) | 45 | a few seconds |
| `pinned_cofactors.py` | Double pinning of the run cofactors m (binary ending from the run after, ternary ending from the run before) and the excess bits along slow paths (notes section 46) | 46 | a few seconds |
| `crease_laws.py` | Whole-digit rules for each step in base 2 and base 3, digits added by a run, the clock law, and the two transition laws (notes section 47) | 47 | about 2 min |
| `push_transitions.py` | Which (kind, binary change, ternary change) step can follow which, along every path (notes section 47) | 47 | about 1 min |
| `order_budget.py` | The order budget: longest run of odd steps made after a number has read its own digits, for each digit length (notes section 47) | 47 | about 25 s |
| `wrap_shifts.py` | Where the +1s move a ternary wrap: mismatches against the start's clock, where they sit, and their effect at the tide (notes section 48) | 48 | about 1 min |
| `ternary_zones.py` | Halvings against the ternary zones on trips to the tide: gains, losses and step kinds by zone (notes section 48) | 48 | a few seconds |
| `ternary_links.py` | Exact ternary cost of drops, runs and links, the table of possible link changes, and forced-sign links (notes section 48) | 48 | about 1 min |
| `pinned_stretches.py` | Stretches of consecutive pinned run links along paths, and the biggest rises inside them (notes section 49) | 49 | about 10 s |
| `run_periodicity.py` | What follows a run repeats when the run length changes by 2^(T-1) (notes section 49) | 49 | a few minutes |
| `run_budget.py` | The run-length budget: continuations that can follow a run of a fixed cofactor, and exact shares of the next run length over a full period (notes section 49) | 49 | about 10 s |
| `small_cycles/finite_check.py` | Small positive cycles (Stérin–Woods Open Problem 3.2): the exact finite check for u up to 5,000 and every surviving window (notes section 50; written by the independent reviewer) | 50 | about 2 min |
| `small_cycles/brute_force.c` | Small positive cycles: every x up to N against every allowed number of steps, both readings of the bound (notes section 50) | 50 | compile with gcc -O2; about 1 min for N = 10^9 |
| `small_cycles/parity_vectors.c` | Small positive cycles: every step pattern up to 27 steps solved for x and checked (notes section 50) | 50 | a few minutes |
| `small_cycles/offset_check.py` | The offset bound 2^(m-u)(3^u - 2^u) over every step pattern up to 16 steps (notes section 50) | 50 | about 30 s |
| `fair_block_depth.py` | The fair block at every depth: the constant D_k on aligned blocks of 4^k hub indices, and the average slope exactly 1 (notes section 51) | 51 | about 3 min |
| `climb_joins.py` | Joining a climb on the way up: where smaller paths join, and through which ladder number (notes section 53) | 53 | about 1 min |
| `paradox_runs.py` | The paradoxical trips through runs: the run push law, each run's push, the loss from joining a run partway, the near misses, and the finite proof that every trip of 9 to 92 steps passes through 137, 206, 103, 155, 233 (notes section 54) | 54 | a few seconds |
| `paradox_backward.py` | The long paradoxical trips rebuilt backward from 27's path, how each one joins it, and the split into descent and ride (notes section 54) | 54 | about 1 s |
| `ladder_remainders.py` | The ladder x → 4x + 1 takes every remainder on division by 3^j once per 3^j rungs (notes section 55) | 55 | a few seconds |
