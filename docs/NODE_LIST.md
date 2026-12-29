# Node list

The plain-language list the network was built from. The built network's
own record is each node's `formalization.yaml`, rendered in `GRAPH.md`.

Each node is one group of related claims. For each: what it says in plain
words, the Lean names in `rns_sieve_6.lean` (or the companion file named),
what it rests on, and its verification status.

**Status key**
- **Clean** — `#print axioms` confirmed to show only `propext`,
  `Classical.choice`, `Quot.sound`.
- **Cited** — a published theorem, stated precisely in Lean, whose proof is
  taken from the literature and has not been reproduced in Lean.
- **Conditional** — the step is proved, but its input is an open conjecture,
  held as a named hypothesis.

Every Clean status below was confirmed by `#print axioms` runs reported by
Geoffrey Fischer on 2026-11-03.

---

## Foundations

### 1. `Wheel6` — the 6n±1 wheel
Every prime above 3 leaves remainder 1 or 5 on division by 6.
- Lean: `prime_gt_three_is_candidate` (Part A, Step 1)
- Rests on: Mathlib only
- Status: Clean

### 2. `CRT` — one big cycle is the same as many small wheels
A position in the combined cycle of all the wheels carries exactly the same
information as one position on each individual wheel.
- Lean: `crt_map_bijective` (Part A, Step 3)
- Rests on: Mathlib's Chinese Remainder Theorem
- Status: Clean

### 3. `SquareRootShield` — trial division only needs small wheels
A number from 2 up to the ceiling is prime exactly when no prime smaller than
it, and at or below the square root of the ceiling, divides it.
- Lean: `square_root_shield`
- Rests on: Mathlib only
- Status: Clean

### 4. `Admissibility` — which offset patterns no wheel rules out
An offset pattern only has to be checked at the wheels no larger than the
number of offsets; the pattern {0, 2, 4} fails at the wheel of size 3; an
evenly spaced run passes exactly when every wheel up to its length divides
the spacing (the Lagrange–Waring condition, stated for patterns: both
directions, any spacing).
- Lean: `admissible_of_small_primes`, `zero_two_admissible`,
  `zero_two_four_not_admissible`, `ap_offsets_admissible_iff`
- Rests on: Vocabulary only
- Status: Clean

---

## Counting survivors

### 5. `SurvivorCount` — the exact number of open positions
The number of positions in the combined cycle that survive every wheel is
the product, over the wheels, of the open positions on each one: one at the
wheel of size 2 and two fewer than the wheel size elsewhere for the twin pattern (a number and the number two above it),
and the wheel size minus `w` for a general pattern.
- Lean: `twin_survivor_count`, `local_survivor_count`, `general_survivor_count`
- Rests on: `CRT` (the source's admissibility hypothesis is unused and
  was dropped)
- Status: Clean

### 6. `SingularSeries` — the correction constant exists and is positive
Each wheel's correction factor differs from 1 by an amount that shrinks
like one over the wheel size squared, so the product over all wheels
converges, and for an admissible pattern the result is strictly positive.
The exact surviving fraction equals the correction product times the naive
independent-blocking guess.
- Lean: `abs_singular_series_factor_sub_one_le`, `factor_multipliable`, `hardy_littlewood_constant_pos`,
  `local_density_factorization`
- Rests on: `SurvivorCount` (local density only; the other claims rest on
  nothing)
- Status: Clean; the same results are also packaged, Comparator-ready, in
  the separate `HardyLittlewood` repository

### 7. `TwinConstant` — the classical twin-prime constant is recovered
For the twin pattern, the constant built from the wheels equals the
textbook value: 2 times the product, over odd primes, of one minus one over
(the prime minus one) squared.
- Lean: `twin_prime_constant_eq_classical` (Bonus section)
- Rests on: `SingularSeries`
- Status: Clean

### 8. `Pruning` — which starting positions are worth testing
For any spacing, the number of starting positions left to test for an evenly
spaced prime run is an exact product over the wheels: one fewer than the wheel
size where the wheel divides the spacing, and the run length fewer elsewhere
(0 when the run is at least as long as the wheel).
- Lean: `card_wheel_survivors_gen_ap_offsets`
- Rests on: `SurvivorCount` (with no admissibility hypothesis on the survivor
  count, `Admissibility` is not needed)
- Status: Clean

### 9. `WheelOrder` — what each wheel adds when wheels arrive in order
Bringing wheels in one at a time, the positions a wheel blocks for the
first time equal the open positions left by every earlier wheel times the
full size of every later wheel. Separately, from any 6n±1 position, the next
number with a chosen last digit is reached in the raw digit distance or at
most one further step of 10.
- Lean: `wheel_marginal_new_formula` (Part F); `wheel_gap_floor` (Part G)
- Rests on: no other node (Part G uses the `is_candidate` definition, not
  the `Wheel6` claim)
- Status: Clean

---

## Certificates and runs

### 10. `ShieldCertificates` — certifying primes, and why prime runs stop
If a set of wheels covers every prime up to the square root of the ceiling,
surviving them (no smaller wheel in the set divides the number) proves a
number from 2 up to the ceiling prime, for single numbers, evenly spaced
runs in either direction, and offset patterns. Conversely, a prime wheel
that does not divide the spacing must divide one term of any run as long as
the wheel itself, which caps the length of prime runs starting above the
wheel and forces the Lagrange–Waring condition, with its one exception, on
all prime runs. From a cutoff to just below its square, a number is prime
exactly when no wheel below the cutoff divides it.
- Lean: `prime_of_shield_cover`, `active_primes_cover`,
  `family_prime_of_shield_cover`,
  `forward_ap_prime_of_active_shield`, `backward_ap_prime_of_active_shield`,
  `tuple_prime_of_active_shield`, `ap_hits_wheel`,
  `ap_prime_run_length_lt_of_lt_start`, `ap_prime_run_forces_divisibility`,
  `window_prime_iff`, `window_twin_iff`, `backward_ap_hits_wheel`,
  `backward_ap_prime_run_length_lt_of_lt_bottom`,
  `backward_ap_prime_run_forces_divisibility`
- Rests on: `SquareRootShield` (the certificates and windows) and
  `Admissibility` (`ap_prime_run_forces_divisibility` and its backward
  version: a prime run's offset pattern is admissible, so
  `ap_offsets_admissible_iff` gives the divisibility)
- Status: Clean

---

## Infinitude

### 11. `Infinitude` — two independent proofs that primes never run out
Euclid's argument using the combined cycle plus one; and a counting
argument: every number is a square times a square-free number, and with a
fixed finite set of wheels there are too few such pairs to make every number.
- Lean: `euclid_primes_unbounded`, `squarefree_primes_unbounded`
- Rests on: Vocabulary only
- Status: Clean

### 12. `ColumnStructure` — how the two columns multiply
A product of two numbers from the 6n-1 column lands in the 6n+1 column,
and so on for all four combinations; each prime above 3 hits the 6n-1
column at exactly one position per cycle; every number in the 6n-1 column
has a prime factor from that same column.
- Lean: `columns_multiply`, `col_minus_periodicity`,
  `col_minus_has_minus_prime_factor`,
  `col_minus_composite_has_proper_minus_factor`
- Rests on: `Wheel6`
- Status: Clean

### 13. `DirichletColumns` — both columns hold infinitely many primes
- Lean: `col_minus_primes_infinite`, `col_plus_primes_infinite`,
  `col_minus_primes_unbounded`, `col_plus_primes_unbounded` (Part I)
- Rests on: no other node; only Mathlib's Dirichlet theorem and the column
  definitions
- Status: Clean

---

## Conditional results (rest on open conjectures)

### 14. `HardyLittlewood` — the conjecture, and what it would give
The prime-pattern count is stated to grow like the constant times the
number divided by its logarithm raised to the number of offsets. Proved: if
that holds for the twin pattern, there are infinitely many twin primes.
- Lean: `hardy_littlewood_conjecture` (stated, open);
  `infinite_twin_primes_of_hardy_littlewood_conjecture`
- Rests on: `SingularSeries` and `Admissibility` (positivity of the constant,
  and admissibility of {0, 2}); open input `hardy_littlewood_conjecture`
- Status: Conditional, Clean

### 15. `HensleyRichards` — Hardy and Littlewood's two conjectures clash
If an admissible pattern packs more offsets into a window than there are
primes up to that length, Conjecture A (every admissible pattern
repeats forever) and Conjecture B (prime counts are subadditive) cannot both
hold.
- Lean: `HL_A_and_B_incompatible` (Part J)
- Rests on: no other node; `HL_conjecture_A`, `HL_conjecture_B` appear only
  inside the conclusion (not both true)
- Status: Clean. Proved outright, given a dense admissible pattern; the
  pattern itself is not exhibited

### 16. `LinearForms` — Dickson's conjecture gives Sophie Germain primes
The pair "a number and twice it plus one" passes the linear-forms version
of admissibility; so Dickson's conjecture would give infinitely many Sophie
Germain primes.
- Lean: `sophieGermainSystem_admissible`,
  `sophie_germain_conjecture_of_LinearForms_conjecture` (Part K)
- Rests on: Vocabulary; open input `LinearForms_conjecture`
- Status: Conditional, Clean

### 17. `GapConjectures` — Legendre, Brocard, Oppermann, Andrica
Each named survivor bound, a statement about one window just above a square
(the every-window forms are false, corrected 2026-12-27), implies its
conjecture; Oppermann's conjecture implies both Andrica's and Legendre's, giving Legendre two independent
routes.
- Lean (`rns_open_conjectures.lean`):
  `legendre_conjecture_of_jacobsthal_bound`,
  `brocard_conjecture_of_four_survivors_bound`,
  `oppermann_conjecture_of_oppermann_bound`,
  `andrica_conjecture_of_oppermann_conjecture`,
  `legendre_conjecture_of_oppermann_conjecture`
- Rests on: no other node; open inputs
  `jacobsthal_bound_holds`, `four_survivors_bound_holds`,
  `oppermann_bound_holds`, `oppermann_conjecture`
- Status: Conditional, Clean
- Notes: [`BROCARD_NOTES.md`](BROCARD_NOTES.md) records the Brocard window
  worked in wheel terms (2026-11-11) and the known method behind each idea:
  the grid is Legendre's sieve, lone marks are Buchstab's identity, the
  medium-wheel split is the factor-shape split of Harman's sieve.

---

## Companion files

### 18. `SophieGermainWheel` — where Sophie Germain primes can sit
Every Sophie Germain prime above 3 lies in the 6n-1 column; none ends in the
digit 7; so above 5 its last digit is 1, 3 or 9.
- Lean (`sophie_germain_wheel.lean`): `sophie_germain_mod_six`,
  `sophie_germain_not_ends_in_seven`, `sophie_germain_last_digit`
- Rests on: `Wheel6`, `WheelOrder` (the last-digit wheel from Part G)
- Status: Clean

### 19. `GapTracks` — which gaps each column allows
The smaller of two twin primes above 3 always lies in the 6n-1 column, and
the smaller of two cousin primes in the 6n+1 column. In general, a gap
starting from the 6n-1 column never leaves remainder 4 on division by 6, and
a gap starting from the 6n+1 column never leaves remainder 2; a gap that is a
multiple of 6 keeps both primes in the same column. One claim is refuted
rather than proved: the wheel number between two primes six apart (the one
in the other column) is not always composite (5, 7, 11 is a counterexample).
- Lean (`twin_cousin_sexy_tracks.lean`, `prime_gap_track_constraint.lean`):
  `twin_prime_mod_six`, `cousin_prime_mod_six`, `sexy_prime_same_track`,
  `sexy_middle_not_always_blocked`,
  `prime_gap_forbidden_four_from_six_minus_one`,
  `prime_gap_forbidden_two_from_six_plus_one`,
  `prime_gap_same_track_of_six_dvd`
- Rests on: `Wheel6`
- Status: Clean

### 20. `DudekJohnston` — a near-prime between every pair of squares
Between every two consecutive squares there is a number with at most four
prime factors, counted with repetition. This is a proved weakening (preprint arXiv:2501.18048)
of Legendre's conjecture, which asks for a prime there.
- Source: Dudek and Johnston, *Almost primes between all squares*,
  arXiv:2501.18048 (2025), Theorem 1.2
- Lean (`dudek_johnston_rns.lean`): `dudek_johnston_statement` (stated),
  `dudek_johnston_almost_primes_between_squares` (proof is `sorry`)
- Rests on: the paper
- Status: Cited. The small cases check out by computation, but they use
  `native_decide`, which relies on the extra axiom `Lean.ofReduceBool`.

---

## New work in this repository

### 21. `UniformSubdivision` — equal shares of survivors in equal intervals
With one wheel rotating and the rest frozen, the full cycle splits into as
many equal intervals as the rotating wheel's size minus one, each holding one
frozen cycle's worth of survivors. By column, a rotating wheel on the 6n+1
side keeps every column's share exact; one on the 6n-1 side swaps columns,
so the count up to the end of each interval is off by the two columns'
difference in the overhang.
- Prior work: Lehmer, Canad. J. Math. 7 (1955), Theorem 4 (the whole-count
  form is a special case); restated by Grob and Schmitt, arXiv:1905.03117
  (2019), Theorems 6-9. The 6n+1-side column form uses Lehmer's mechanism;
  the 6n-1-side correction was not found in the literature searched.
- Lean: `frozen_wheels_repeat`, `one_wheel_removed`, `uniform_subdivision`,
  `uniform_subdivision_plus_side`, `uniform_subdivision_minus_side`,
  `column_frozen_repeat`, `column_one_wheel_removed` (proved in `RNSSolutions/UniformSubdivision.lean`; no source file)
- Rests on: Vocabulary only
- Status: Clean. All seven claims proved; `#print axioms` shows only the
  standard three (Geoffrey Fischer, 2026-11-04). Checked numerically
  beforehand on 3,647 cases.

### 22. `LehmerSplit` — Lehmer's even split
If one wheel leaves remainder 1 on division by a chosen number of intervals, the survivors of the cycle split evenly across that many equal intervals (endpoints rounded down). With wheels 2 and 3 frozen, each column splits evenly when a wheel leaves remainder 1 on division by the least common multiple of 6 and the number of intervals. UniformSubdivision's whole-count claim is the case of the rotating prime minus one intervals.
- Sources: [D. H. Lehmer, The distribution of totatives, Canad. J. Math. 7 (1955), 347-357](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/A1B6054448396406512E4ECE51DC6ADD/S0008414X00030467a.pdf/distribution_of_totatives.pdf) — Theorem 4 is the whole-count form
- Lean: `lehmer_even_split`, `lehmer_even_split_column` (proved in `RNSSolutions/LehmerSplit.lean`)
- Rests on: `UniformSubdivision`
- Status: Clean. Both claims proved; `#print axioms` shows only the standard three.

### 23. `SurvivorSymmetry` — survivors are mirror-symmetric
Within one cycle (a position at most the cycle length), a position survives the wheels exactly when its reflection in the combined cycle survives. Counting form (Legendre's mirror for phi(x, a)): for a non-empty set of wheels and a point before the end of the cycle, the survivors up to the point and up to its mirror point together number one full cycle's survivors. Proved for any wheel sizes; Lehmer's and Legendre's statement is the case of distinct primes.
- Sources: [Legendre's formula (MathWorld), the identity phi(t, k) = phi(m_k) - phi(m_k - t - 1, k)](https://mathworld.wolfram.com/LegendresFormula.html) — the counting form, as Legendre's mirror identity for phi(x, a); [D. H. Lehmer, The distribution of totatives, Canad. J. Math. 7 (1955), 347-357](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/A1B6054448396406512E4ECE51DC6ADD/S0008414X00030467a.pdf/distribution_of_totatives.pdf) — Theorem 1; [G. F. Grob and M. Schmitt, Cycles and Patterns in the Sieve of Eratosthenes, arXiv:1905.03117, Theorem 2](https://arxiv.org/abs/1905.03117) — restates it
- Lean: `survivor_reflection`, `survivor_count_reflection` (proved in `RNSSolutions/SurvivorSymmetry.lean`)
- Rests on: Vocabulary and Mathlib only
- Status: Clean. Both claims proved; `#print axioms` shows only the standard three (2026-11-05).

### 24. `SpreadBounds` — how unevenly survivors can spread
Any two stretches of the same length hold survivor counts differing by at most two to the number of wheels. With wheels 2 and 3 frozen, the two columns' survivor counts up to any point differ by at most two to the number of remaining wheels. Both checked numerically beforehand (4,761 cases; the column imbalance reaches 18 at the wheels up to 23, against a bound of 128).
- Sources: [D. H. Lehmer, The distribution of totatives, Canad. J. Math. 7 (1955), 347-357](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/A1B6054448396406512E4ECE51DC6ADD/S0008414X00030467a.pdf/distribution_of_totatives.pdf) — Theorems 9 and 10, the interval form
- Lean: `interval_spread_bound`, `column_imbalance_bound` (proved in `RNSSolutions/SpreadBounds.lean`)
- Rests on: `Sawtooth`
- Status: Clean. Both claims proved; `#print axioms` shows only the standard three.

### 25. `ColumnAction` — how a wheel moves the columns
Multiplying by a number keeps the 6n-1 and 6n+1 columns in place if the number leaves remainder 1 on division by 6, and swaps them if it leaves remainder 5; every prime above 3 is such a number. It states the column rule by remainders; ColumnStructure's columns_multiply states the same rule for products of two column entries. Cross-referenced, not joined; no other node rests on it.
- Sources: [Modular arithmetic (Wikipedia)](https://en.wikipedia.org/wiki/Modular_arithmetic) — remainders multiply, the standard fact behind how a wheel moves the columns; the column form is the network's own
- Lean: `column_action` (proved in `RNSSolutions/ColumnAction.lean`)
- Rests on: Vocabulary and Mathlib only
- Status: Clean. The claim is proved; `#print axioms` shows only the standard three (2026-11-04).

### 26. `ShareBounds` — the survivor share falls like one over the logarithm
With the wheels below a bound, the surviving share of the cycle is at most one over the logarithm of the bound, and the twin share is at most twice the square of that. Checked numerically beforehand for wheels up to 200,000; the share times the logarithm approaches 0.5615, the constant in MertensThird.
- Sources: [Mertens' theorems (Wikipedia)](https://en.wikipedia.org/wiki/Mertens%27_theorems) — Mertens' third theorem gives the limit 0.5615 that the survivor share times the logarithm approaches; [J. B. Rosser and L. Schoenfeld, Approximate formulas for some functions of prime numbers, Illinois J. Math. 6 (1962), 64-94](https://projecteuclid.org/download/pdf_1/euclid.ijm/1255631807) — a sharper explicit bound of the same kind, proved analytically; this node's bound is weaker and proved directly
- Lean: `survivor_share_le_inv_log`, `twin_share_le_two_inv_log_sq` (proved in `RNSSolutions/ShareBounds.lean`)
- Rests on: `SurvivorCount`
- Status: Clean. Both claims proved; `#print axioms` shows only the standard three.

### 27. `TwinShare` — the twin share of the survivors
Among all survivors of a cycle, the twin survivors make up exactly the product over the wheels from 3 up of the wheel size minus 2 over the wheel size minus 1. That product splits into the partial twin-prime constant times the share the odd wheels leave open.
- Sources: [J. S. Birdsey and G. Schay, A Sieve for Twin Primes, arXiv:1906.09220](https://arxiv.org/abs/1906.09220) — the exact share their second method uses
- Lean: `twin_share_eq_prod`, `twin_share_split` (proved in `RNSSolutions/TwinShare.lean`)
- Rests on: `SurvivorCount`
- Status: Clean. Both claims proved; `#print axioms` shows only the standard three (2026-11-04).

### 28. `InadmissibleOccurrences` — inadmissible patterns sit next to their blocking wheel
If an offset pattern covers every position on some wheel, every prime occurrence of it contains that wheel's prime, so it occurs only finitely often. Corollary: the prime-gap block 2, 4, 2, 4, 2 occurs only at 5, 7, 11, 13, 17, 19. Proved directly from the definition of w; Admissibility's claims are not needed.
- Sources: [DeepMind formal-conjectures, OeisA1223.conjecture (statement; proof hosted by Epoch AI)](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/1223.lean) — statement this settles
- Lean: `inadmissible_occurrence_contains_prime`, `gap_block_24242_unique` (proved in `RNSSolutions/InadmissibleOccurrences.lean`)
- Rests on: Vocabulary and Mathlib only
- Status: Clean. Both claims proved; `#print axioms` shows only the standard three (2026-11-04).

### 29. `GapCertificate` — the Lacampagne-Selfridge counterexample
For the wheels up to 13 (cycle 30030), the gaps between consecutive survivors take every even value from 2 to 22 except 20 (22 is the largest gap, checked numerically, not proved here). This refutes de Polignac's 1849 guess (every even gap up to twice the second-largest wheel occurs) and Erdős's first guess for this cycle (every even value up to the largest gap occurs; Erdős Problem 854). Erdős asked for large enough cycles, so that eventual form stays open. Every survivor gap is even.
- Sources: [M. Ziller, On differences between consecutive numbers coprime to primorials, arXiv:2007.01808 (2020)](https://arxiv.org/abs/2007.01808) — records de Polignac's guess and tabulates the missing gaps (Table 1); this node proves the wheels-up-to-13 row; [T. F. Bloom, Erdős Problem 854](https://www.erdosproblems.com/854) — Erdős's guess and the Lacampagne-Selfridge computation at 2·3·5·7·11·13; [DeepMind formal-conjectures, Erdős Problem 854](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/854.lean) — states the problem
- Lean: `survivor_gaps_even`, `survivor_gaps_30030_miss_20`, `survivor_gaps_30030_present`, `de_polignac_gap_guess_false`, `erdos_first_guess_fails_at_13` (proved in `RNSSolutions/GapCertificate.lean`)
- Rests on: Vocabulary and Mathlib only
- Status: Clean. All 5 claims proved; `#print axioms` shows only the standard three (2026-11-05).

### 30. `BlockingRuns` — blocking runs and the largest survivor gap
A setting of the wheels (one blocked position per wheel) is a shift of the ordinary sieve, by the Chinese Remainder Theorem; so a run of consecutive numbers can be blocked by some setting exactly when some gap between consecutive survivors is at least one longer. This is proved for each length; so the longest blocked run is one less than the largest survivor gap (Jacobsthal's function of the cycle length, standard background). Once JacobsthalQuadratic is added (planned), such runs will be at most a constant times the square of the number of wheels.
- Sources: [DeepMind formal-conjectures, Erdős Problem 687 / Green's Open Problem 46](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/687.lean) — states the problem
- Lean: `blocked_run_is_shift`, `longest_blocked_run_eq_max_gap_sub_one` (proved in `RNSSolutions/BlockingRuns.lean`)
- Rests on: `CRT`
- Status: Clean. Both claims proved; `#print axioms` shows only the standard three.

### 32. `BirdseySchay` — the twin share carried below the ceiling
Birdsey and Schay's heuristic: the twin pairs below a prime's square are about
e^γ/2 times the twin share for the wheels up to that prime (the product of
(wheel − 2)/(wheel − 1), wheels from 3 up) times the number of primes below the
square. The heuristic is open and stated only as the hypothesis of three claims.
Proved without it: the corrected share times log q tends to half the twin-prime
constant (`corrected_share_limit`, from `TwinShare` and `ShareAsymptotics`), and
neighbouring primes have ratio tending to 1 (`next_prime_ratio`, from the prime
number theorem). Proved from it: the twin count is Hardy and Littlewood's
prediction at the prime squares (`twin_count_at_squares`) and then at every
bound (`birdsey_schay_implies_twin_asymptotic`), by squeezing each bound
between neighbouring prime squares. So the single Mertens correction lands
exactly on Hardy and Littlewood's constant. Joined to `HardyLittlewood`, the
heuristic gives infinitely many twin primes
(`birdsey_schay_implies_infinite_twin_primes`). Numerically, below 9973²: 438,192
twin pairs against the heuristic's 410,353 (ratio 1.068) and the plain
Hardy–Littlewood term's 387,236 (ratio 1.132).
- Sources: [J. S. Birdsey and G. Schay, A Sieve for Twin Primes, arXiv:1906.09220](https://arxiv.org/abs/1906.09220) — the heuristic (Eq. 14) and Eq. 16; [OEIS A005597](https://oeis.org/A005597) — the twin-prime constant
- Lean: `corrected_share_limit`, `next_prime_ratio`, `twin_count_at_squares`, `birdsey_schay_implies_twin_asymptotic`, `birdsey_schay_implies_infinite_twin_primes`
- Rests on: `TwinShare`, `ShareAsymptotics`, `PrimeNumberTheorem`, `TwinConstant`, `SingularSeries`, `Admissibility`, `HardyLittlewood`
- Open inputs: `birdsey_schay_heuristic`
- Status: Built clean 2026-11-09 (standard axioms only); conditional on the heuristic for the last three claims (the third added 2026-12-23)

### 33. `LargestGap` — the largest gap from the proportional share
Adding one wheel at most doubles the largest gap between the survivor count and its proportional share, minus one over the new prime (Codecà and Nair 1998, Theorem 1(i)). The gap bound is stated at the whole numbers: at most the bound at the top of each jump, at least minus the bound just before the next whole number, which is the same as a bound at every real point. Proof: by Meissel's identity the new gap is the old gap at the point minus the old gap at the point divided by the new prime; comparing with the first survivor above (or the last one below) the point divided by the new prime gives two bounds, and one of them always reaches twice the bound minus one over the new prime. Checked numerically beforehand on 156 cases (wheels from 2 to 13, cycles up to 100,000). As proved, differs from the plan: the bound is proved in this discrete form directly, with no supremum over real fractions. Still planned: the exact mean-square formula.
- Sources: [P. Codecà and M. Nair, Extremal values of Delta(x,N), Canad. Math. Bull. 41 (1998), 335-347](https://doi.org/10.4153/CMB-1998-046-3) — Theorem 1(i); Theorem 3(i) for the mean square
- Lean: `largest_gap_add_wheel` (step, assembled) (with `share`, `gap_bound`) (`RNSSolutions/LargestGap.lean`); still planned: `mean_square_gap`
- Rests on: `UniformSubdivision` (`frozen_wheels_repeat`, `one_wheel_removed`); planned also `Sawtooth`
- Scope: mean_square_gap: Tier 3: its proof integrates the squared gap over the cycle (Theorem 4(v), via Franel's formula) and needs real integration.
- Status: Partly built. `largest_gap_add_wheel` built on GitHub, standard axioms only (2026-12-08). `mean_square_gap` planned.

### 34. `LehmerExcess` — the closed form for the 6n-1 type (Codecà–Nair)
When every wheel leaves remainder one less than the number of intervals (for six intervals, every wheel on the 6n-1 side), the survivor count's excess over its proportional share at the end of each interval except the last (for at least one wheel) has an exact closed form, of size two to the number of wheels times the distance of the fraction from one half. The 6n-1 side of Lehmer's picture, and the natural partner to UniformSubdivision's 6n-1-side claim. Checked numerically beforehand on 1,479 cases.
- Sources: [P. Codecà and M. Nair, Extremal values of Delta(x,N), Canad. Math. Bull. 41 (1998), 335-347](https://doi.org/10.4153/CMB-1998-046-3) — Theorem 2 and the identity in its proof (read from the paper); [D. H. Lehmer, The distribution of totatives, Canad. J. Math. 7 (1955), 347-357](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/A1B6054448396406512E4ECE51DC6ADD/S0008414X00030467a.pdf/distribution_of_totatives.pdf) — Theorem 8, as recorded in the node list; not yet checked against the paper
- Lean: `lehmer_excess_closed_form` (proved in `RNSSolutions/LehmerExcess.lean`)
- Rests on: `Sawtooth`
- Status: Clean. The claim is proved; `#print axioms` shows only the standard three.

### 35. `GermainCriterion` — Germain's exact criterion for an even split
Cut the cycle of two prime wheels into a given number of equal parts. The survivors split evenly exactly when one wheel leaves remainder 1 on division by the number of parts, or the first wheel's square leaves remainder 1 and the second wheel is the negative of the first (Germain 2005, Corollary 1.4). Both halves are built. The "if" half is remainder arithmetic alone. The "only if" half is Erdős's conjecture on Lehmer's even split (Hall and Shiu 2002), reached by Germain's route through odd Dirichlet characters, his Theorem 1.1 for distinct prime wheels, and the nonvanishing of L-functions, with the Hurwitz zeta value at 0 from HurwitzZetaZero. Everything rests on Mathlib alone.
- Improves: LehmerSplit gives an even split when one wheel leaves remainder 1, for any number of wheels. For two wheels this node adds the second sufficient case (the second wheel the negative of the first, with the first wheel's square leaving remainder 1), which LehmerSplit does not cover.
- Sources: [J. Germain, The distribution of totatives, Canad. Math. Bull. 48 (2005), 211-220](https://doi.org/10.4153/CMB-2005-019-9) — Theorem 1.1 and Corollary 1.4, both proved here (Corollary 1.4 by its proof (ii)), with the two-part exception to Theorem 1.1 recorded; [R. R. Hall and P. Shiu, The distribution of totatives, Canad. Math. Bull. 45 (2002), 109-114](https://doi.org/10.4153/CMB-2002-012-1) — proves Erdős's conjecture (the "only if" half of Corollary 1.4), reproved here by Germain's route; its ordering-of-residues theorem is false as stated for composite moduli (smallest case 8 parts with residues 1, 3, 5), though the triples its reduction produces were all fine in 8,012 checked cases
- Lean: `two_wheel_split_of_remainders`, `odd_primitive_LFunction_zero_ne_zero`, `odd_primitive_weighted_sum_ne_zero`, `character_transform`, `weighted_sum_eq_LFunction_zero`, `odd_weighted_sum_ne_zero_iff`, `coprime_split_iff_characters`, `all_residues_split_iff_wheels`, `split_add_wheel`, `split_fewer_parts`, `split_remove_dividing_wheel`, `two_parts_exception`, `split_iff_nondividing_wheels`, `germain_theorem`, `eq_one_of_odd_characters`, `two_wheel_remainders_of_split`, `two_wheel_split_iff` (proved in `RNSSolutions/GermainCriterion.lean`)
- Rests on: `Sawtooth`, `HurwitzZetaZero`
- Status: Clean. All 17 claims proved; `#print axioms` shows only the standard three (2026-11-05).

### 36. `Sawtooth` — the survivor count minus its proportional share
The survivors up to any point are a signed count over the ways of choosing
some of the wheels: the bound divided by the product of the chosen wheels,
plus for an even number chosen and minus for an odd number (Legendre). At a
fraction of the cycle, the survivors minus their proportional share, times
the fraction's denominator, are minus a signed sum of remainders, one for
each choice of wheels. So the split at that fraction is even exactly when
the remainders cancel.
- Prior work: the classical identity (Legendre's count with the Möbius
  function); the starting point of Germain, Canad. Math. Bull. 48 (2005),
  Theorem 1.1, which writes it over divisors with fractional parts.
- Lean: `legendre_count`, `sawtooth_identity`,
  `even_split_iff_remainders_cancel`, `column_legendre_count` (proved in `RNSSolutions/Sawtooth.lean`;
  no source file)
- Rests on: Vocabulary only
- Status: Clean. All four claims proved; `#print axioms` shows only the
  standard three (Geoffrey Fischer, 2026-11-04). Checked numerically beforehand on
  16,065 cases (wheels from 2 to 13, up to 14 intervals, fractions past the
  end of the cycle included).

### 42. `JacobsthalQuadratic` — the quadratic bound on Jacobsthal's function (outside source)
For k at least 1, every run of consecutive integers longer than a constant times the square of k contains a number coprime to any positive number with at most k distinct prime factors. Proved in Lean by OpenAI (September 2026); answers the quadratic question in Erdős Problem 970 (Jacobsthal's conjecture). The exact order of magnitude stays open.
- Sources: [OpenAI math, Jacobsthal quadratic bound (Lean)](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/NumberTheory/Jacobsthal/Conclusions/QuadraticBound.lean#L13) — the outside Lean proof this node cites; [T. F. Bloom, Erdős Problem 970](https://www.erdosproblems.com/970) — the problem the quadratic bound solves
- Outside proof: openai/math, [QuadraticBound.lean#L13](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/NumberTheory/Jacobsthal/Conclusions/QuadraticBound.lean#L13). Listed as solved in DeepMind's formal-conjectures (ErdosProblems/970.lean), which links this proof. Check its toolchain and axioms before citing.
- Rests on: Mathlib only
- Scope: Outside source.
- Status: Planned outside source

### 43. `RoughInPrimeGaps` — almost every prime gap holds a survivor of the wheels below its length (outside source)
Almost every gap between consecutive primes contains a number whose smallest prime factor is at least the gap's length: a survivor of every wheel smaller than the gap. Proved unconditionally by Gafni and Tao, answering Erdős Problem 682; proved in Lean in plby/lean-proofs.
- Sources: [A. Gafni and T. Tao, Rough numbers between consecutive primes, arXiv:2508.06463 (2025)](https://arxiv.org/abs/2508.06463) — the proof; [DeepMind formal-conjectures, Erdős Problem 682](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/682.lean) — the Lean statement
- Outside proof: plby/lean-proofs, [Erdos682.lean#L5018](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos682.lean#L5018). The statement is erdos_682 in DeepMind's formal-conjectures (ErdosProblems/682.lean), which links this proof and marks it solved. The same file proves in place that the 30030 cycle gives exceptional gaps whenever both ends are prime (erdos_682.variants.dickson_counterexample): a counterexample to the stronger "every large gap" form, conditional on Dickson's conjecture. Check toolchain and axioms before citing.
- Rests on: Mathlib only
- Scope: Outside source.
- Status: Planned outside source

### 44. `BonseCeiling` — from four wheels on, the ceiling sits inside one cycle
For every prime from 11 on, its square (the ceiling of the wheels below it)
is smaller than the product of the wheels below it (their combined cycle).
With 2, 3, 5 the ceiling 49 lies outside the cycle 30; once 7 is in, the
ceiling 121 lies inside the cycle 210, and it stays inside.
- Prior work: Bonse's inequality (1907).
- Lean: `ceiling_inside_cycle` (proved in `RNSSolutions/BonseCeiling.lean`;
  no source file). Strong induction over the primes, using Bertrand's postulate
  from Mathlib.
- Rests on: Vocabulary only
- Status: Clean. Proved; `#print axioms` shows only the standard three
  (Geoffrey Fischer, 2026-11-05).

### 45. `PillaiBrauer` — runs where no member is coprime to all the others
Among any 16 or fewer consecutive positive integers one is coprime to all the
others (Pillai; now proved here). From 17 on this fails through the wheels up to 13:
every member of the run 2184 to 2200 shares one of 2, 3, 5, 7, 11, 13 with
another member, and shifting by any multiple of the cycle 30030 keeps that.
- Prior work: Pillai (1940), Brauer (1941).
- Lean: `pillai_sixteen`, `pillai_witness_17`, `pillai_witness_17_repeats`
  (all proved in `RNSSolutions/PillaiBrauer.lean`)
- Rests on: Vocabulary only
- Status: Clean. All three claims proved; `#print axioms` shows only the
  standard three (witness claims: Geoffrey Fischer, 2026-11-05; `pillai_sixteen`:
  GitHub Actions build, 2026-11-05).
- How `pillai_sixteen` is proved: two members of a run of at most 16 differ by
  at most 15, so a prime dividing both is a wheel up to 13. A member is
  coprime to all the others as soon as every wheel up to 13 dividing it has no
  other multiple in the run, which depends only on the run's start in the
  cycle 30030. The kernel checks every start of the cycle and every length
  from 1 to 16 (`decide +kernel`, 30 separate block checks; about 3.5 minutes
  of build time).

### 46. `KanoldBound` — every stretch of 2^k numbers holds a survivor of k wheels
For any k prime wheels, every stretch of two to the k consecutive numbers
contains a survivor, so the largest survivor gap is at most two to the number
of wheels. Kanold's explicit bound on Jacobsthal's function.
- Prior work: Kanold, Math. Ann. 170 (1967).
- Lean: `stretch_holds_survivor` (cited, not proved)
- Rests on: Vocabulary only
- Status: Cited (2026-11-05). Checked numerically for every set of up to six
  wheels from the primes up to 23. A Lean proof is future work.

### 47. `MenonIdentity` — a gcd sum over the survivors of one cycle
For prime wheels, the gcds of (survivor minus one) with the cycle length, added
over the survivors of one cycle, total the survivor count times two to the
number of wheels.
- Prior work: Menon, J. Indian Math. Soc. 29 (1965).
- Lean: `menon_wheel_sum` (proved in `RNSSolutions/MenonIdentity.lean`)
- Rests on: Vocabulary only
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub
  Actions build, 2026-11-05). Checked numerically first for every set of wheels
  from the primes up to 13.
- How it is proved: the gcd is the sum of the totients of its divisors; swapping
  the sums, each divisor d of the cycle counts the survivors leaving remainder 1
  on division by d. Those are 1 + d·t for t below the cofactor e, and since d is
  invertible modulo e their remainders run once through every remainder, so φ(e)
  of them survive. Each divisor then gives φ(d)·φ(e) = φ(cycle), and the cycle
  of k wheels has 2^k divisors. Elementary; no Chinese Remainder Theorem
  machinery needed.

### 48. `GallagherAverage` — the wheel correction is 1 on average
Averaged over all patterns of k distinct offsets from 1 to h, the
Hardy-Littlewood constant tends to 1 as h grows.
- Prior work: Gallagher, Mathematika 23 (1976); Kowalski (2008); Pintz (2010).
- Lean: `singular_series_average_one` (cited, not proved). A proof would rest on
  `SingularSeries`.
- Rests on: Vocabulary only
- Status: Cited (2026-11-05).

### 49. `LongGaps` — blocked runs become long prime gaps (outside source)
Planned outside source. OpenAI proved in Lean (unrefereed preprint) that the largest prime gap below X is at least a constant times log X (log log X)^2 log log log log X / (log log log X)^2, beating Rankin's 1938 bound by a factor of log log X and also exceeding the Ford–Green–Konyagin–Maynard–Tao bound and GPT 5.6 Sol's. The method blocks a run with one residue class per wheel and shifts it to a start where every member is composite; that step is BlockingRuns' content. The bounds of Westzynthius, Erdős and Rankin would follow as short corollaries.
- Sources: [OpenAI, Improved long gaps between primes (2026)](https://cdn.openai.com/pdf/51126fac-1b68-4128-9666-c908bcc16033/long_gaps.pdf) — the theorem and its Lean proof; [T. F. Bloom, Erdős Problem 4 (erdosproblems.com)](https://www.erdosproblems.com/4) — explains how covering a run with one class per wheel gives long prime gaps
- Outside proof: openai/LongGapsBetweenPrimes, [LongGapsBetweenPrimes.lean](https://github.com/openai/LongGapsBetweenPrimes/blob/main/LongGapsBetweenPrimes.lean). Unreviewed AI-attributed preprint with a complete Lean proof; check its toolchain and axioms before citing. The natural link here is from BlockingRuns.
- Rests on: Mathlib only
- Scope: Outside source.
- Status: Planned outside source

### 50. `PrimeGapsBridge` — the network's admissibility is PrimeGapsLib's
The network's admissibility (fewer occupied positions than the wheel size)
equals Axiom Math's PrimeGapsLib definition (some residue class missed at
every prime), copied word for word. So PrimeGapsLib's results on admissible
sets, including gaps of at most 246 infinitely often under Bombieri-Vinogradov,
apply to the network's patterns unchanged.
- Lean: `admissible_iff_primegaps` (proved in `RNSSolutions/PrimeGapsBridge.lean`)
- Rests on: Vocabulary only
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub
  Actions build, 2026-11-05).

### 51. `RamanujanSums` — the survivor pattern's frequencies, wheel by wheel
Ramanujan's sum for the combined cycle (the survivors of one cycle, turned by
a frequency and added up) is a product over the wheels: wheel size minus 1 if
the wheel divides the frequency, minus 1 if not.
- Prior work: the squarefree case of Kluyver's evaluation (1906).
- Lean: `cycle_root`, `ramanujan_sum` (defined here; Mathlib has no Ramanujan
  sums), `ramanujan_wheel_product` (proved in `RNSSolutions/RamanujanSums.lean`)
- Rests on: Vocabulary only
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub
  Actions build, 2026-11-05).

### 52. `BrunTwinSum` — removed 2026-12-27
- It stated Brun's theorem word for word as `BrunTheorem` (node 70) does. After the
  outside review it was folded into `BrunTheorem`, which now carries its sources
  (Brun 1919, the lean-lang.org problem list entry) and justifications.

### 53. `GapMoments` — the survivor gaps are spread as evenly as their average allows
The gaps between consecutive survivors of one cycle, raised to any fixed power
and added up, are at most a constant times their total if every gap were the
average gap.
- Prior work: Erdős's conjecture; Hooley (powers below 2); Montgomery and
  Vaughan, Ann. of Math. 123 (1986), all powers.
- Lean: `gap_moment_bound` (cited, not proved)
- Status: Cited (2026-11-05). Checked numerically for every set of wheels from
  the primes up to 13 at powers 1/2, 1, 2, 3 (constant at most 2.1).

Not stated: Erdős's 1962 result that Jacobsthal's function is typically close
to its average-gap prediction. Its exact normalization could not be confirmed
from a primary source, so it is left out rather than stated wrongly.

### 54. `SophieGermainPowers` — on the wheel of size 2p+1, p-th powers have three positions
For a Sophie Germain prime p, every p-th power sits at position 0, 1 or -1 on
the wheel of size 2p+1 (Fermat's little theorem); so if that wheel blocks a
sum of three p-th powers, it blocks one of the three numbers.
- Lean: `pth_power_positions`, `three_powers_blocked`
- Rests on: Vocabulary only
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub
  Actions build, 2026-11-05).

### 55. `SophieGermainTheorem` — Fermat's first case for Sophie Germain primes
For a prime p with 2p+1 prime, x^p + y^p + z^p = 0 forces p to divide x y z;
for odd p, x^p + y^p = z^p has no solution with p dividing none of x, y, z.
The proof uses the wheel of size 2p+1 twice: on x, y, z, and on the p-th roots
of the pairwise sums y+z, z+x, x+y.
- Prior work: Sophie Germain (about 1823); formalized in Isabelle by
  Ballenghien (2025). No Lean formalization found.
- Lean: `sophie_germain_theorem`, `fermat_first_case`
- Rests on: `SophieGermainPowers` (both claims)
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub
  Actions build, 2026-11-05).

### 56. `GermainAuxiliary` — Sophie Germain's theorem with any suitable wheel
A prime wheel q is auxiliary for an odd prime p when no two p-th power
positions sit next to each other and p is not at a p-th power position. If one
exists, x^p + y^p + z^p = 0 forces p to divide x y z. The wheel 2p+1 is
auxiliary for Sophie Germain primes; the wheels 29 and 53, checked position by
position by Lean's kernel, are auxiliary for 7 and 13, which are not Sophie
Germain primes, giving the first case of Fermat's Last Theorem for 7 and 13.
- Prior work: Sophie Germain (Legendre, 1823); formalized in Isabelle by
  Ballenghien (2025).
- Lean: `auxiliary_prime_theorem`, `sophie_germain_wheel_auxiliary`,
  `auxiliary_seven`, `auxiliary_thirteen`, `fermat_first_case_seven`,
  `fermat_first_case_thirteen`
- Rests on: `SophieGermainPowers` (for the Sophie Germain link)
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub
  Actions build, 2026-11-05).

### 57. `Schatunowsky` — 30 is the largest number whose survivors are all prime
Treat a number as a cycle: its survivors are the numbers below it sharing no
factor with it. For 30 every survivor other than 1 is prime. If a prime's
square lies below a number and the prime does not divide it, that square is a
composite survivor; so every prime below the ceiling's root must be a wheel of
the number. Bonse's inequality then puts the product of those wheels above
the next ceiling once the wheels reach 7, and below that only 30 fits.
- Prior work: Schatunowsky (1893); Pambuccian (2015) derives it from Bonse's
  inequality.
- Lean: `ceiling_forces_wheels`, `thirty_survivors_all_prime`,
  `schatunowsky_bound`
- Rests on: `BonseCeiling` (for the bound)
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub
  Actions build, 2026-11-05).

### 58. `HurwitzZetaZero` — the Hurwitz zeta function at 0
For 0 < x ≤ 1 the Hurwitz zeta function at 0 equals 1/2 − x. This turns
L-function values into finite sums over a cycle's residues, the analytic input
`GermainCriterion` needs beyond Mathlib. Mathlib's even part at 0 and its
functional equation reduce it to Mathlib's `sinZeta x` at 1. Abel summation
and dominated convergence show that this is the sum of the sawtooth's Fourier
series, and Abel's limit theorem sums that series to π(1/2 − x). This fills
the case s = 0 that Mathlib's `hurwitzZeta_neg_nat` leaves as a TODO, and
could be offered to Mathlib.
- Prior work: Apostol, Introduction to Analytic Number Theory (1976),
  Thm 12.13.
- Lean: `hurwitz_zeta_at_zero`, `sin_zeta_at_one`, `sawtooth_partial_sums`,
  `sin_zeta_at_one_eq_series`
- Rests on: Mathlib only
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub
  Actions build, 2026-11-05).
- Later, to look at (an alternative proof): the residue theorem route. Riemann's Hankel-loop formula
  for the Hurwitz zeta function becomes, at s = 0, a loop integral of
  e^(−az)/(z(1 − e^(−z))) whose only enclosed pole, at z = 0, has residue
  1/2 − a. The residue step fits Mathlib's Cauchy integral formula on circles,
  but Mathlib has no Hankel loops and no general residue theorem, and the loop
  formula would still have to be tied to Mathlib's `hurwitzZeta` at s = 0 by
  analytic continuation.

### 59. `FortunateCeiling` — what lands on a prime just above the cycle
Add a number above 1 to the combined cycle of the wheels. If the sum is prime,
a wheel dividing the number would divide the sum too, and the sum is larger
than the wheel; so no wheel divides the number. The ceiling argument then
applies: below the next prime's square the number is prime, a composite one is
at least that square, and below the next prime's cube a composite one is a
product of exactly two primes. This settles the RNS half of two open
statements in DeepMind's `formal-conjectures`:
- Fortune's conjecture (every Fortunate number is prime): every Fortunate
  number is at least the next prime, and is prime whenever it lies below the
  next prime's square, so the conjecture follows from that ceiling bound
  (`fortune_of_ceiling`). The bound itself is open.
- OEIS A038771 (smallest composite that lands on a prime): never below the next
  prime's square, for every wheel count, which is the "ratio at least 1" half
  of the Greathouse–Ordowski conjecture; and Kamenetsky's conjecture (always
  two prime factors) holds whenever the value is below the next prime's cube
  (`semiprime_conjecture_of_cube`). The cube bound is open.
The definitions follow `formal-conjectures` (`Wikipedia/FortuneConjecture.lean`,
`OEIS/38771.lean`) with the same wheels and indexing; two bridge claims tie
Mathlib's `primorial` and the product of the first primes to the network's
`primorial_modulus`.
- Prior work: OEIS A005235, A038771; the existence of a composite that lands
  on a prime uses Dirichlet's theorem, as in `formal-conjectures`' `a_n_exists`.
- Lean: `shift_avoids_wheels`, `shift_prime_below_ceiling`,
  `composite_shift_at_least_ceiling`, `composite_shift_semiprime_below_cube`,
  `first_primes_eq_cycle`, `primorial_eq_cycle`, `fortunate_spec`,
  `fortunate_at_least_next_prime`, `fortunate_prime_below_ceiling`,
  `fortune_of_ceiling`, `smallest_composite_shift_spec`,
  `smallest_composite_shift_floor`,
  `smallest_composite_shift_semiprime_below_cube`, `semiprime_conjecture_of_cube`
- Rests on: `ShieldCertificates` (`window_prime_iff`, for the three
  prime-below-the-ceiling claims); everything else on Mathlib only
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub
  Actions build, 2026-11-05).

### 60. `AlmostPrimeWindow` — survivors between the cutoff and its cube
Take the wheels below a cutoff. From the cutoff up to its cube, a number no
wheel divides is a prime or a product of exactly two primes: every prime
factor is at least the cutoff, so three would already reach the cube. The
composite survivors are exactly the products of two primes each at least the
cutoff. This is the almost-prime mechanism behind Chen's theorem. It also
places the parity problem exactly: in this window a survivor is prime
precisely when its number of prime factors is odd, and the wheels by
themselves cannot tell one factor from two.
- Prior work: the standard step behind sifting at the cube root (Chen's
  theorem); the parity problem (Selberg; Tao's 2007 exposition).
- Lean: `window_almost_prime`, `window_composite_iff`,
  `window_prime_iff_odd_factors`
- Rests on: Vocabulary only. Generalises `FortunateCeiling`'s cube claim.
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub
  Actions build, 2026-11-06).

### 61. `TuranCycle` — Turán's sieve, exactly, on the positions 1 to N
At each position, count the wheels dividing it (its hits). Over the positions
1 to N the hits total the multiples of each wheel, and the squared hits total
the multiples of the least common multiple of each ordered pair of wheels,
both exactly. Turán's second-moment inequality, proved for any counting
function on any finite set, then bounds the survivors, which have no hits.
Weak (about 15,100 allowed against the true 5760 for the wheels up to 13 on
one cycle), but the first step from exact counts to sieve bounds, with every
ingredient exact.
- Prior work: Turán (1934), the second-moment proof of Hardy–Ramanujan.
- Lean: `hits_sum`, `hits_sq_sum`, `turan_inequality`, `turan_wheels`
- Rests on: Vocabulary only
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub
  Actions build, 2026-11-06).

### 62. `BrunPureSieve` — truncated inclusion–exclusion for the wheels
Count the survivors of prime wheels among the positions 1 to N by
inclusion–exclusion over sets of wheels. Stopping after the sets of at most an
even number of wheels gives at least the true count; stopping after an odd
number gives at most it (the Bonferroni inequalities); going all the way is
exact (Legendre's identity). The proof groups the subsets of each position's
hit set by size, and Mathlib's partial alternating binomial sum
(`Int.alternating_sum_range_choose_eq_choose`) does the rest. Brun's pure
sieve, the starting point of his sieve and of the fundamental lemma.
- Prior work: Brun (1915, 1919); Bonferroni inequalities; Legendre.
- Lean: `bonferroni_even`, `bonferroni_odd`, `legendre_exact`, `bonferroni_even_fn`,
  `bonferroni_odd_fn`, `twin_bonferroni_upper`
- Rests on: Vocabulary only
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub
  Actions build, 2026-11-06).
- Brun stage 1 (added 2026-11-06): the same truncation works for any function
  of the position, not only the position itself. A position survives when no
  wheel divides the function's value there. Applied to the product of a
  position and the position two further on, this gives Brun's upper bound for
  twin survivors: the count is at most inclusion–exclusion stopped at an even
  number of wheels. Clean; standard three axioms only.

### 63. `MertensThird`, `PrimeNumberTheorem`, `CeilingOvershoot` — stated and connected
`MertensThird` and `PrimeNumberTheorem` were metadata only; both now have Lean
statements. For Mertens' third theorem the one result taken from PNT+ is the
remainder bound `Mertens.E₃.abs_le` (blueprint 7.1.8), copied word for word
with the definition `E₃` (blueprint 7.1.6); PNT+'s `Mertens.lean` and its one
non-Mathlib import contain no `sorry` (checked at commit 127b50e, 2026-10-19).
The identity (blueprint 7.1.7: the survivor share is e^(-γ) e^(E₃(x)) / log x)
is proved here, adapted from PNT+, and the limit form (share times log x tends
to e^(-γ)) follows. `CeilingOvershoot` is then a step: with the wheels up to
the square root of x, x times the survivor share over the number of primes up
to x tends to 2e^(-γ), about 1.1229. Below the ceiling the survivors are
exactly the primes, so the wheel product overshoots them by about 12%.
Numerically 0.91 at a thousand, 1.05 at ten million.
- Lean: `mertens_third_remainder` (outside, PNT+ word for word),
  `survivor_share_eq_exp_remainder`, `mertens_third_limit`, `pnt_equivalent` (outside, PNT+ `pi_alt'`
  word for word), `prime_number_theorem`, `ceiling_overshoot`
- Rests on: PNT+ (two outside claims)
- Status: the identity and the three steps are Clean (GitHub Actions build,
  2026-11-06); the two outside claims are cited. By text search the PNT+
  chain behind `pi_alt'` has two `sorry` lemmas (`prelim_decay_2`,
  `prelim_decay_3` in `Wiener.lean`) that nothing in that chain uses; a
  `#print axioms` run inside PNT+ would confirm.

### 64. `ShareAsymptotics` — how fast the survivor and twin shares shrink
With the wheels up to n, the share of the cycle that survives, times log n,
tends to e^(-γ) (about 0.5615); so `ShareBounds`' bound (at most 1/log) is
sharp up to that factor. The twin share times log² n tends to the twin-prime
constant times e^(-2γ) (about 0.4162). Twice the odd twin product (over the
odd primes of 1 − 1/(p−1)²) is proved equal to `TwinConstant`'s classical
twin-prime constant, which `TwinConstant` proves equal to the Hardy–Littlewood
constant of the twin pattern. In general, for any nonempty admissible offset
pattern with k offsets, its share of the cycle times (log n)^k tends to its
Hardy–Littlewood constant times e^(-kγ): the wheel-side form of the
Hardy–Littlewood prediction, exact in everything but Mertens. Numerically
0.56144, 0.41618, and 0.50583 for the pattern 0, 2, 6 (limit 0.50589), at n a
million.
- Lean: `survivor_share_asymptotic`, `twin_share_asymptotic`,
  `odd_twin_product_eq_classical`, `twin_share_asymptotic_classical`,
  `pattern_share_asymptotic`
- Rests on: `SurvivorCount`, `TwinShare`, `SingularSeries`, `MertensThird`
  (hence on the PNT+ remainder bound)
- Status: Clean. Steps proved; `#print axioms` shows only the standard three
  (GitHub Actions build, 2026-11-06).

Not given new nodes, because the network already has them: Legendre's
identities for the survivor count (periodicity and the one-wheel recurrence
are `UniformSubdivision.frozen_wheels_repeat` and `one_wheel_removed`; the
mirror is `SurvivorSymmetry`; the signed count is `Sawtooth.legendre_count`),
and Dirichlet's theorem for the columns (`DirichletColumns`).

---

## Candidate formalizations (not yet started)

The scoped items below now appear on [`GRAPH.md`](../GRAPH.md) as planned
nodes (grey dashed boxes), with the outside Lean results they cite drawn as
purple outside-source nodes. Each node's page under `docs/nodes/` records
its planned claims, scope and evidence.

Results from the literature on how survivors spread out, each stated in
wheel terms. All are finite counting statements about the combined cycle,
so they fit the RNS vocabulary directly. Statements marked "checked" held
in a numerical test (4,761 cases: wheel sets drawn from the primes up to 19,
up to 24 equal intervals).

### 65. `BrunTwinCount` — counting the twin multiples of a set of wheels (Brun stage 2)
Take distinct prime wheels and their product. Among the positions 1 to N,
count those where the product divides the position times the position two
further on. In one full cycle of the product there are one such position for
the wheel at 2 and two for every other wheel, multiplied together. So up to
N the count is N times that number divided by the product, off by at most
that number. The proof goes one cycle at a time: full cycles each add the
same amount and the leftover piece adds between nothing and one cycle's worth.
Inside a cycle the positions are the residues of the product; the Chinese
Remainder Theorem splits them into residues of each wheel, and for one wheel
the residue times the residue two further on is zero only at zero and at
minus two (the same residue for the wheel at 2).
- Prior work: Brun (1919); standard in every sieve text.
- Lean: `twin_multiples_count` (with `twin_rho`)
- Rests on: Vocabulary only
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub
  Actions build, 2026-11-06).

### 66. `BrunTruncation` — stopping early for a product of shares (Brun stage 3)
Give each wheel a share between zero and one. The share escaping every wheel
is the product of one minus each share. Expand it by inclusion–exclusion and
stop after the sets of at most some number of wheels: stopping at an even
number overestimates, at an odd number underestimates, and the error is at
most the sum, over the sets of one more wheel, of the product of their
shares. That sum is at most the total share raised to that number, divided
by its factorial. Proved by adding one wheel at a time.
- Prior work: Brun (1919); the Bonferroni inequalities for independent events.
- Lean: `truncation_error`, `esymm_power_bound`
- Rests on: Vocabulary only
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub
  Actions build, 2026-11-06).

### 67. `BrunTwinBound` — Brun's twin bound with every error term (Brun stage 4)
Joins stages 1 to 3. The twin survivors of a set of prime wheels up to N
are at most N times the product of one minus each wheel's twin share, plus
N times the truncation error from stage 3, plus the total number of twin
roots over the sets of wheels used. A wheel's twin share is one half for the
wheel at 2 and two over the wheel otherwise. Also: a twin prime pair whose
smaller member is at least L survives every wheel below L, so the twin prime
pairs up to N are at most L plus the twin survivors of the wheels below L.
- Prior work: Brun (1919).
- Lean: `twin_sifted_bound` (step), `twin_count_le_sifted`
- Rests on: `BrunPureSieve.twin_bonferroni_upper`, `BrunTwinCount.twin_multiples_count`,
  `BrunTruncation.truncation_error` (arrows in `RNSSolutions/Assemble.lean`)
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub
  Actions build, 2026-11-06).

### 68. `MertensSecond` — the sum of the reciprocals of the primes
The sum of one over each prime up to x is the logarithm of the logarithm of
x, plus a constant, plus a remainder at most a constant over the logarithm of
x. This is an outside claim: PNT+ proves it with explicit constants
(`Mertens.sum_prime_div_eq` with `Mertens.E₂p.abs_le`), and the claim here
asks only for some constants. From it, as a step: the sum is at most the
logarithm of the logarithm plus a constant.
- Prior work: Mertens (1874); PrimeNumberTheoremAnd.
- Lean: `mertens_second_remainder` (outside), `prime_reciprocal_upper` (step)
- Status: the step is clean (standard three axioms); the outside claim is cited, not rebuilt.

### 69. `BrunAnalytic` — how few twin primes there are
For the wheels below L, the product of one minus each twin share is the twin
share of the cycle, so `ShareBounds` bounds it by twice one over the
logarithm of L, squared. Then the choice: with u the eighth root of the
logarithm of N, take the wheels below about e to the u to the sixth and stop
inclusion–exclusion after the sets of about 46 u wheels. Each part of
`BrunTwinBound`'s bound is then at most a small multiple of N over the
logarithm of N to the three halves; in all, from some point on, the twin
prime pairs up to N are at most 5 N over the logarithm of N to the three
halves. The power is more than one, which is what makes the sum of the
reciprocals of the twin primes converge.
- Prior work: Brun (1919), who obtains the sharper power two with a log log
  factor; three halves is what the summation needs.
- Lean: `twin_product_bound`, `twin_prime_count_bound` (steps)
- Rests on: `SurvivorCount`, `ShareBounds`, `BrunTwinBound`, `BrunTruncation`,
  `MertensSecond`. In `RNSSolutions/Assemble.lean` every arrow inside the
  network is joined; the one remaining hypothesis is the outside claim
  `MertensSecond.mertens_second_remainder`.
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub
  Actions build, 2026-11-06).

### 70. `BrunTheorem` — the reciprocals of the twin primes have a finite sum
Brun's theorem. `BrunAnalytic` bounds the twin pairs up to N by a constant
times N over (log N) to the three halves, so `PatternReciprocals`' general
fact, with the power 3/2, makes the sum of 1/p over the smaller twins finite;
each term 1/p + 1/(p + 2) is at most 2/p.
- Prior work: Brun (1919).
- Lean: `twin_reciprocal`, `brun_theorem` (step)
- Rests on: `PatternReciprocals.summable_of_count_bound_rpow` and
  `BrunAnalytic.twin_prime_count_bound`. The whole chain, from the
  wheels to the sum, is joined in `RNSSolutions/Assemble.lean` as
  `brun_theorem_of_mertens_second`: its one hypothesis is the outside claim
  `MertensSecond.mertens_second_remainder` (PNT+).
- The chain: `BrunPureSieve` (truncated inclusion–exclusion, twin pattern) →
  `BrunTwinCount` (twin multiples, one cycle at a time) → `BrunTruncation`
  (error of stopping early) → `BrunTwinBound` (the bound with every error
  term) → `BrunAnalytic` (the choice of wheels and stopping point) → here,
  with `PatternReciprocals` (a count bound with a log power above 1 makes the
  reciprocals summable) as the second arrow in.
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub
  Actions build, 2026-11-06).

### Where to look first

Places already found to hold results, statements or tools these items need.
Check here before searching again. Links pinned to a commit were current on
2026-11-04.

**Lean projects with proofs to cite (as purple outside-source nodes)**
- [PrimeNumberTheoremAnd (PNT+)](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd)
  — Mertens' three theorems (`PrimeNumberTheoremAnd/IEANTN/Mertens.lean`;
  third theorem `E₃.abs_le`), the prime number theorem (`pi_alt'`,
  `chebyshev_asymptotic` in `Consequences.lean`), Dirichlet's theorem in
  prime-number-theorem form (`WeakPNT_AP` in `Wiener.lean`), the Selberg
  sieve (`Mathlib/NumberTheory/Sieve/`) and Brun-Titchmarsh
  (`BrunTitchmarsh.lean`). Builds on Lean v4.35.0. For: CeilingOvershoot,
  BirdseySchay, any future Brun's-theorem work.
- [openai/math](https://github.com/openai/math) — the quadratic bound on
  Jacobsthal's function, with Lean proof and preprint (September 2026). For:
  BlockingRuns; replaces Jacobsthal as a target of our own.
- [plby/lean-proofs](https://github.com/plby/lean-proofs) — Lean proofs of
  Hooley's exponential distribution of survivor gaps (Erdős 235) and the
  Montgomery-Vaughan gap moments (Erdős 220), both about survivors of
  primorial cycles. Possible outside sources for future gap nodes.
- plby/lean-proofs also proves Gafni and Tao's theorem (Erdős 682): almost
  every prime gap contains a survivor of every wheel smaller than the gap
  (`src/latest/ErdosProblems/Erdos682.lean`; paper arXiv:2508.06463).
  Drawn on the graph as the outside source `RoughInPrimeGaps`.
- [30k30/scholia](https://github.com/30k30/scholia) — Lean glue from
  Jacobsthal's function to Erdős 687 (blocking runs). For: BlockingRuns.
- [epoch-research/LeanOpenProblems-results](https://github.com/epoch-research/LeanOpenProblems-results)
  — the outside proof of the 2, 4, 2, 4, 2 gap-block statement. For:
  InadmissibleOccurrences (proved directly from `w`; Admissibility is only related).
- [Selberg sieve package](https://reservoir.lean-lang.org/@amellendijk/selbergSieve)
  (Arend Mellendijk) — now folded into PNT+; the natural base for Brun's
  theorem.

**Statement collections (to align statements and avoid duplicate work)**
- [DeepMind formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
  — statements with `sorry`, tagged open or solved, often linking outside
  proofs. Relevant files: `OEIS/1223.lean`, `ErdosProblems/854.lean`,
  `682.lean`, `687.lean`, `970.lean`, `235.lean`, `220.lean`,
  `GreensOpenProblems/46.lean`, and `Wikipedia/` (Dickson, TwinPrimes,
  Schinzel, Legendre, Oppermann, Andrica, Brocard).
- [IEANTN](https://github.com/teorth/IEANTN) — the network model this
  repository follows; its nodes are explicit analytic bounds (Dusart's
  prime gaps, Rosser-Schoenfeld, Chebyshev constants). Dusart2018 and
  PrimeInterval are possible cited inputs for gap-conjecture nodes.
- [Lean evaluation leaderboard](https://lean-lang.org/eval/problems/brun_constant_converges/)
  — poses Brun's theorem as a problem; status not yet checked.

**Mathlib at the pinned commit (`0df444a`, v4.33.1), confirmed present**
- `log_add_one_le_harmonic`, `harmonic_le_one_add_log`
  (`NumberTheory/Harmonic/Bounds.lean`) — for ShareBounds.
- `eulerMascheroniConstant` and `tendsto_harmonic_sub_log`
  (`NumberTheory/Harmonic/EulerMascheroni.lean`).
- Chebyshev bounds: `Chebyshev.theta_le_log4_mul_x`, `Chebyshev.theta_ge`,
  `Chebyshev.pi_le_log4_mul_div`, `Chebyshev.pi_ge`
  (`NumberTheory/Chebyshev.lean`).
- Abel summation (`NumberTheory/AbelSummation.lean`).
- `not_summable_one_div_on_primes` (`NumberTheory/SumPrimeReciprocals.lean`).
- Dirichlet's theorem: `Nat.forall_exists_prime_gt_and_modEq`
  (`NumberTheory/LSeries/PrimesInAP.lean`).
- `DirichletCharacter.LFunction_apply_one_ne_zero`
  (`NumberTheory/LSeries/Nonvanishing.lean`) — for GermainCriterion.
- Not in Mathlib: Mertens' theorems, the prime number theorem (use PNT+).

**Papers**
- Lehmer, *The distribution of totatives*, Canad. J. Math. 7 (1955) —
  even splits, symmetry, spread bounds, closed forms. For: LehmerSplit,
  SurvivorSymmetry, SpreadBounds, LehmerExcess, UniformSubdivision.
- Germain, *The distribution of totatives*, Canad. Math. Bull. 48 (2005) —
  exact criterion via odd characters. For: GermainCriterion.
- Codecà and Nair, *Extremal values of Δ(x, N)*, Canad. Math. Bull. 41
  (1998) — largest gap from the proportional share; cites Vijayaraghavan
  (1951), Erdős (1958, 1960), Suryanarayana. For: LargestGap and the
  column-imbalance question. Its primorial conjecture must be read from
  the original.
- Grob and Schmitt, arXiv:1905.03117 (2019); Grob, arXiv:2107.06950 (2021)
  — residue-vector presentation, twin survivor counts.
- Birdsey and Schay, arXiv:1906.09220 (2019) — twin share and the
  one-correction heuristic. For: TwinShare, BirdseySchay.
- Pritchard (1981, 1982) — the wheel sieve and the next-prime-square
  ceiling.
- The full verified list, with links, is in the project's prior-work
  references document on claude.ai.

**Tier 1: elementary, and they strengthen existing nodes**
- **Done (node `LehmerSplit`, 2026-11-04).** **Lehmer's even split, general form** (Lehmer 1955, Thm 4). If one wheel
  leaves remainder 1 on division by a chosen number of intervals, the
  survivors of the cycle split evenly across that many equal intervals
  (endpoints rounded down). `uniform_subdivision` becomes the special case
  of the rotating prime minus one intervals. Checked.
- **Done (node `LehmerSplit`).** **Column form of Lehmer's split.** With wheels 2 and 3 frozen, if some
  wheel leaves remainder 1 on division by the least common multiple of 6
  and the number of intervals, each column splits evenly too. Checked.
- **Done (node `SurvivorSymmetry`, 2026-11-04).** **Mirror symmetry** (Lehmer 1955, Thm 1; Grob and Schmitt 2019, Thm 2).
  A position survives exactly when its reflection in the cycle survives.
  (The interval-by-interval form needs exact endpoints; with rounded-down
  endpoints it fails, as the test showed.)
- **Done (node `SpreadBounds`; rests on `Sawtooth`).** **Spread bound** (Lehmer 1955, Thms 9-10). Any two equal intervals'
  survivor counts differ by at most two to the number of wheels. Checked.
- **Done (node `SpreadBounds`; rests on `Sawtooth`'s column count).** **Column-imbalance bound.** With wheels 2 and 3 frozen, the two columns'
  survivor counts up to any point differ by at most two to the number of
  remaining wheels. Proof by inclusion-exclusion with the column sign.
  Checked.
- **Done (node `ColumnAction`; proved directly, no overlap needed).** **Column action of a wheel.** Multiplying by a prime keeps the 6n-1 and
  6n+1 columns in place if it leaves remainder 1 on division by 6, and
  swaps them if it leaves remainder 5. (The lemma behind both column forms;
  check overlap with `ColumnStructure` first.)

**Tier 2: elementary but longer**
- **Divisibility case of the even split** (Lehmer 1955, Thm 2): if the
  square of the number of intervals divides the modulus, the split is even.
  Only applies to moduli with repeated factors, so outside pure wheel
  cycles; low priority.
- **Done (node `LehmerExcess`; rests on `Sawtooth`).** Proved in the form of Codecà and Nair 1998, Thm 2 (read from the paper). **Lehmer's closed form for 6n-1-type wheels** (Lehmer 1955, Thm 8; not yet checked against Lehmer): when
  every wheel leaves remainder one less than the number of intervals, the
  excess in the first intervals has an exact formula. The 6n-1 side of
  Lehmer's picture, and the natural partner to `uniform_subdivision_minus_side`.
- **Adding one wheel at most doubles the largest gap** (Codecà and Nair
  1998, Thm 1(i), read from the paper): for a squarefree cycle length above
  1 and a new prime not dividing it, the largest gap between the survivor
  count and its proportional share, after adding the prime, is at most twice
  the old one minus one over the new prime. Done (node `LargestGap`,
  2026-12-08), in the discrete form described in the node, with no supremum
  over real fractions and neither the squarefree nor the above-1 hypothesis.
  The original plan was three sessions: (1) the largest gap as a maximum
  over survivor positions, proved equal to their supremum over real
  fractions; (2) their inequalities (7) and (8) by the neighbouring-survivor
  argument; (3) the case split that gives Thm 1(i). Their identity (I) is
  `UniformSubdivision.one_wheel_removed` written as a gap.

**Tier 3: needs heavier Mathlib**
- **Mean-square identity** (Codecà and Nair 1998, Thm 3(i); moved up from
  Tier 2 on 2026-11-04): the average squared gap over the survivor positions
  is one twelfth of two to the number of wheels times the coprime share,
  plus one sixth. The proof integrates the squared gap over the cycle (their
  Thm 4(v), via Franel's formula for integrals of products of sawtooth
  functions), so it needs real integration.
- **Done (node `GermainCriterion`, 2026-11-05; standard axioms only): the "if" half for two wheels, `two_wheel_split_of_remainders`, rests on `Sawtooth`. Analytic input built the same day: L(chi, 0) != 0 for odd primitive chi (Mathlib only), and the weighted residue sum is nonzero, resting on `HurwitzZetaZero` (Apostol Thm 12.13; Mathlib stops short of s = 0, so the network proves it). The character transform (Germain's (3.1), in remainder form, no sawtooth needed) built the same day. Germain's (3.2) for characters that are not primitive built the same day, through Mathlib's LFunction_changeLevel at s = 0. The inversion over characters (3.3) and Germain's Proposition 3.1 (residues coprime to the number of parts) built the same day, through Mathlib's character orthogonality. Cor 3.2 (every residue, wheels only) built the same day. Prop 2.1 (c), (d), (e) built the same day in remainder form ((a) and (b) concern repeated primes, which the network's cycle never has); also recorded that Germain's Theorem 1.1 as printed fails for the wheel 2 with 2 parts, where no odd character exists. Germain's Theorem 1.1 for distinct prime wheels with a wheel not dividing the number of parts built the same day in survivor form (`germain_theorem`, rests on `Sawtooth` and `HurwitzZetaZero`), by dropping the dividing wheels one at a time (`split_iff_nondividing_wheels`). The "only if" half, Erdős's conjecture (Hall-Shiu), built the same day by Cor 1.4 proof (ii) (`two_wheel_remainders_of_split`), with character separation through odd characters (`eq_one_of_odd_characters`); Cor 1.4 in full is `two_wheel_split_iff`. Both rest on `Sawtooth` and `HurwitzZetaZero`, and so on Mathlib alone. Note: Hall-Shiu's ordering-of-residues theorem is false as stated for composite moduli (8 parts, residues 1, 3, 5); Germain's Cor 1.4 checked against 120,660 direct cases.** **Germain's exact criterion** (Germain 2005, Thm 1.1): the survivors
  split evenly across a given number of equal intervals exactly when every
  odd Dirichlet character for that number takes the value 1 at some wheel.
  The proof uses the nonvanishing of Dirichlet L-functions at 1; check
  what Mathlib provides before scoping.
  Staged in three: (1) the sawtooth identity, now node `Sawtooth`;
  (2) the character transform and the "if" direction; (3) the "only if"
  direction, first with nonzero constants for odd characters as a named
  hypothesis.

**From Birdsey and Schay (arXiv:1906.09220, 2019)**
- **Done (node `TwinShare`; rests on `SurvivorCount` only).** **Twin share of the cycle** (Tier 1). Among all survivors of a cycle, the
  twin survivors make up exactly the product, over the wheels from 3 up, of
  the wheel size minus 2 over the wheel size minus 1. Follows from the two
  existing counts in `SurvivorCount`. A companion finite identity splits
  that product into the partial twin-prime constant times the share of
  numbers coprime to the wheels.
- **Their heuristic as a named hypothesis** (Tier 3). Stated as a `Prop`:
  below the next prime's square, the twin primes number the wheel share
  of twins times the count of primes there, times one Mertens correction
  (half of e to the Euler constant), asymptotically. The step from it to
  the twin-prime asymptotic needs the prime number theorem and Mertens'
  product theorem as further inputs; check what Mathlib provides, or take
  them as cited hypotheses. This puts the paper's unproven assumption on
  the graph as an open input, separate from the exact wheel share.

**Survivor share bounds (Tier 1)** — done (node `ShareBounds`; rests on `SurvivorCount`).
- **The survivor share shrinks at least like one over the logarithm.**
  After the wheels up to a given prime, the share of the cycle that
  survives is at most one over the logarithm of that prime plus one.
  Proof: the reciprocal of the share expands into a sum over all numbers
  built from those primes, which includes every number up to the last
  wheel, so it is at least the harmonic sum; Mathlib's
  `log_add_one_le_harmonic` bounds that below by the logarithm. Also
  forces infinitely many primes (link to `Infinitude`). Checked for
  wheels up to 200,000.
- **The twin share shrinks at least like one over the logarithm squared.**
  The share of the cycle surviving the twin pattern is at most twice the
  square of the bound above, since each twin factor is at most the square
  of the plain one. Checked for wheels up to 200,000.

**From DeepMind's formal-conjectures (statements there, proofs not in it)**
- **Done (node `InadmissibleOccurrences`).** **Inadmissible patterns sit next to their blocking wheel** (Tier 1). If
  an offset pattern covers every position on some wheel, then every
  starting point where all members are prime has that wheel's prime as a
  member, so the pattern occurs only finitely often. Corollary: the
  prime-gap block 2, 4, 2, 4, 2 occurs only once, at 5, 7, 11, 13, 17, 19
  (offsets 0, 2, 6, 8, 12, 14 cover every position on the wheel of size
  5). This is `OeisA1223.conjecture` in formal-conjectures, listed as
  solved with the proof hosted elsewhere. Proved directly from `w`; `Admissibility` is only related.
- **Done (node `GapCertificate`, 2026-11-05; standard axioms only): also refutes de Polignac's 1849 guess.** **The Lacampagne-Selfridge counterexample** (Tier 2; Erdos Problem 854).
  For the wheels up to 13 (cycle 30030), the gaps between consecutive
  survivors take every even value up to the largest gap, 22, except 20.
  Erdos had expected every even value up to the largest gap to appear.
  Checked numerically; the smaller cycles 30, 210 and 2310 and the next
  one, 510510, miss no even value. Needs a certificate-style proof as in
  `ShieldCertificates`, since `native_decide` would add an extra axiom and
  plain `decide` is likely too slow at 5,760 survivors. Also includes the
  easy fact that every gap is even.
- **Done in part (node `BlockingRuns`, 2026-11-04; standard axioms only): the first claim, longest blocked run = largest survivor gap − 1, rests on `CRT`.** **Blocking runs and the largest survivor gap** (Tier 2; Erdos Problem
  687, Green's Open Problem 46). Choosing one blocked position on each
  wheel up to a prime is the same as covering a run of consecutive
  numbers by one residue class per prime. The longest run that can be
  covered is one less than the largest gap between survivors of the
  cycle. Proof: a setting of the wheels is a shift of the cycle (Chinese
  Remainder Theorem). formal-conjectures already proves the easy bound
  that a covered run is shorter than the cycle
  (`Erdos687.lt_primorial_of_isCoveredByResidues`). The quadratic bound on
  Jacobsthal's function itself was proved, with Lean, by OpenAI in
  September 2026 (cited in `ErdosProblems/970.lean`); cite it, do not
  redo it.

**From PrimeNumberTheoremAnd (PNT+)**
- **Done (node `CeilingOvershoot`, 2026-11-06; standard axioms only): a step
  from `MertensThird.mertens_third_limit` and `PrimeNumberTheorem.prime_number_theorem`,
  both stated in Lean and taken as named hypotheses. `MertensThird` holds the
  bound on the remainder as the outside claim (PNT+ `E₃.abs_le`) and proves the
  limit form from it (`mertens_third_limit_step`).** **The overshoot at the ceiling** (Tier 2). With the wheels up to the
  square root of a bound, the survivor share times the bound, divided by
  the number of primes up to the bound, tends to twice e to the minus
  Euler's constant (about 1.1229). A short step from two results PNT+
  proves with no `sorry`: Mertens' third theorem (`E₃.abs_le` in
  `PrimeNumberTheoremAnd/IEANTN/Mertens.lean`, the remainder at most a constant
  over the logarithm) and the prime number theorem
  (`pi_alt'` in `Consequences.lean`). PNT+ builds on Lean
  v4.35.0 and this repository on v4.33.1, so take the two results as
  cited hypotheses pointing at PNT+, following the network's pattern,
  rather than adding PNT+ as a dependency.
- PNT+ also proves Mertens' first and second theorems, so the elementary
  share bounds above are not the only route; they remain useful because
  they hold for every wheel with explicit constants.

**Open question (not a formalization target yet)**
- How large the column imbalance can get as wheels are added. Computed up
  to the wheel at 23 (maxima 2, 3, 5, 8, 12, 18); the untwisted analogue is
  studied by Codecà and Nair 1998 and grows at a similar rate. No paper on
  the column version found so far.

---

## Candidates from Ford's sieve notes, Ch. 1-4 (added 2026-11-08)

Planned nodes scoped from Kevin Ford's *Sieve Methods Lecture Notes* (Spring 2023,
[PDF](https://mail.ford126.web.illinois.edu/sieve2023.pdf)), Chapters 1-4, and from the
conjectures of Section 1.8. Each is on [`GRAPH.md`](../GRAPH.md) as a dashed node with
its planned claims, plan and sources. Not yet in Lean; absence of Lean elsewhere was
checked by search only, so confirm with Loogle before starting.

### 71. `GapConstant` — the constant for any even gap
For prime pairs a fixed even gap apart, the wheel-built correction constant equals the twin-prime constant times, for each odd prime dividing the gap, that prime minus one over that prime minus two. So a gap of six has exactly twice the twin constant: the wheel of size 3 blocks one position instead of two, because a gap divisible by 6 keeps both numbers in the same column. Classical (Hardy and Littlewood 1923). As proved: matches the plan, plus one added claim, gap_constant_classical, giving the same result in terms of the classical twin constant.
- Lean: `gap_constant_eq_twin_mul`, `gap_constant_classical`, `sexy_constant_eq_two_twin`, `goldbach_constant` (with `odd_divisor_correction`, `goldbach_constant_of`)
- Rests on: `SingularSeries`, `TwinConstant`
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub Actions build, 2026-11-08).

### 72. `PolyaCutoff` — sifting to Polya's cutoff gives the Hardy-Littlewood constant exactly
If the wheels run only up to the power one over e to Euler's constant (about 0.56) of the range, the share of the cycle surviving an admissible pattern, times the logarithm of the range to the number of offsets, tends to the pattern's Hardy-Littlewood constant. So the conjectured constant comes out of the wheels alone, with no correction. For a single offset this matches the prime number theorem, in contrast to CeilingOvershoot, where wheels up to the square root overshoot by twice e to minus Euler's constant. Pólya's observation, made rigorous by Banks, Ford and Tao. As proved: matches the plan, for every nonempty admissible pattern, with the wheels up to the integer part of x to the power e to minus Euler's constant; joined to the PNT+ outside claim for Mertens' third theorem in Assemble.
- Lean: `polya_cutoff_share`; joined to the PNT+ outside claim as `polya_cutoff_share_of_mertens_third`
- Rests on: `ShareAsymptotics`
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub Actions build, 2026-11-08).

### 73. `BadWheels` — which wheels block fewer positions for linear forms
For a pattern of linear forms whose two coefficients share no factor, a wheel blocks at most one position per form, and it blocks fewer exactly when it divides the bad product: the leading coefficients times the cross differences over ordered pairs of distinct forms. For the two columns 6n-1 and 6n+1 (forms 6n+5 and 6n+7) that product is -5184 = -2^6 3^4, so the wheels 2 and 3 are the only exceptions: the 6n±1 wheel is exactly the removal of the bad wheels. Ford, Theorem 2.5 (first part) and Lemma 7.7. As proved, differs from the plan: each form's two coefficients must share no factor (an added hypothesis); the bad product of the two columns is -5184, not 432 as first planned (the conclusion, wheels 2 and 3 only, is unchanged); and no claim of LinearForms is imported, only its encoding of a form as a pair of numbers, so the planned arrow from LinearForms is not drawn.
- Lean: `blocked_le_card`, `blocked_eq_card_iff`, `twin_columns_bad_wheels`, `divisors_pairwise_coprime` (with `blocked`, `form_roots`, `cross`, `bad_product`)
- Rests on: Vocabulary and the form encoding of `LinearForms` (no claim imported)
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub Actions build, 2026-11-08).

### 74. `BrunHooley` — Hooley's product of truncated sieves
Split the wheels into ranges and stop inclusion-exclusion separately in each range, early for large wheels and late for small ones; the product of these upper sieves is again an upper sieve. This gives an upper bound of the right order for any pattern and any number of wheels, needing only that each wheel's share is about the pattern size over the wheel on average. The Brun-Hooley sieve, Ford Sections 2 and 3. As proved, differs from the plan: proved are Ford's Lemma 2.1 (the product of upper sieves is an upper sieve, with its expansion) and Theorem 2.3 in two forms: survivors at most X times the product over the ranges of (one minus the shares, multiplied out, plus the total share to the power b+1 over (b+1)!), plus the remainders of the choices of at most b wheels per range; and the same with e to the sum of each range's error over its product. Sifting is of the values of a finite set of positions, so patterns fit directly. Of Theorem 2.4 the general step is proved (brun_hooley_order): distinct even stopping points with every range's total share at most L and product at least v give the factor e^(e^L / v), whatever the number of ranges; and choice_product_le bounds the product of a choice by the product of y_i^(b_i). Still planned: the concrete ranges z^(1/4^j) with stopping points 2^(j-1) under Ford's kappa, B hypothesis (brun_hooley_ford). The remainders are stated per choice of wheels from each range, not per squarefree modulus; for disjoint ranges these agree.
- Lean: `combined_eq_product`, `product_upper_sieve`, `brun_hooley_bound`, `product_exp_bound`, `brun_hooley_bound_exp`, `brun_hooley_order`, `choice_product_le` (with `sieve_sum`, `is_upper_sieve`, `combined_sieve_sum`, `small_sets`, `sifted_positions`, `choice_count`, `choice_remainder`); still planned: `brun_hooley_ford`
- Rests on: `BrunPureSieve` (`bonferroni_even_fn`), `BrunTruncation` (`truncation_error`, `esymm_power_bound`)
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub Actions build, 2026-11-09). Ford's concrete Theorem 2.4 still planned.

### 75. `PatternUpperBound` — every pattern of linear forms is at most its conjectured order
For a pattern of primitive linear forms, the positions up to N where every form is prime number at most a constant depending only on the number of forms, times the bad factor, times N over the logarithm of N to the number of forms. The bad factor is the product, over the wheels larger than the number of forms that divide the bad product, of (the wheel minus the positions it blocks) over (the wheel minus the number of forms): for a pair at gap h it is the gap's own correction, for the Sophie Germain pair it is 1. Covers twins, triples, pairs at any gap and Sophie Germain pairs. Ford, Theorem 2.5. As proved, differs from the plan: Selberg's sieve (SelbergBound) in place of the Brun-Hooley sieve, with every wheel above the number of forms kept in at its own share; the singular series is replaced by its bad-wheel factors; the constant is not given as a number; admissibility is not assumed. The lower bound for Selberg's sum (Ford's Theorem 4.4) is proved for any number of forms.
- Lean: `pattern_multiples_count`, `pattern_sieve_bound`, `pattern_selberg_sum_lower`, `pattern_count_le` (with `pattern_value`, `blocked_count`, `pattern_rho`, `primitive_forms`, `pattern_wheels`, `pattern_wheel_product`, `pattern_sifted`, `pattern_selberg_sum`, `bad_factor`, `pattern_count`)
- Rests on: `SelbergBound`, `BadWheels`
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub Actions build, 2026-11-15).

### 76. `GapPairs` — prime pairs at any gap, and Goldbach pairs, by the gap's own constant
Prime pairs up to N a fixed gap apart, and the ways of writing a number as a sum of two primes, number at most 40000 N over log N squared, times the gap's own correction from GapConstant, times the gap over Euler's phi of the gap; in terms of the totient alone, 40000 N over log N squared times the cube of the gap over its totient. After Ford, Corollary 2.6. As proved, differs from the plan: the node rests on SelbergTwinRails, not on PatternUpperBound, and Ford's corollary has the first power of the gap over its totient where this has the correction times the first power (at most the cube). The first-power form is still planned (PatternUpperBound).
- Lean: `pair_factor_le_correction`, `correction_le_totient_ratio_sq`, `gap_pair_bound`, `goldbach_pair_bound`, `gap_pair_bound_totient`, `goldbach_pair_bound_totient` (with `totient_ratio`)
- Rests on: `SelbergTwinRails`
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub Actions build, 2026-11-14).
- Added 2026-11-15: `gap_pair_bound_ford` (the gap's correction alone, from `PatternUpperBound`), `correction_le_two_totient_ratio` (the correction is at most twice the gap over its totient), `gap_pair_bound_ford_totient` (Ford's Corollary 2.6, the first power of the gap over its totient). Clean (GitHub Actions build, 2026-11-15). Goldbach pairs keep the earlier form: their forms have a negative coefficient.

### 77. `PatternReciprocals` — reciprocal sums converge for every pattern of two or more
For every pattern of two or more offsets, the reciprocals of the positions where the position plus every offset is prime add up to a finite total. Brun's theorem for twins is the case of the pattern 0, 2; triples such as 0, 2, 6 and pairs at any gap are covered too. First a general fact: if the positions with some property, up to any point past a start, number at most a constant times that point over the square of its logarithm, their reciprocals add up to a finite total. As proved, differs from the plan: the node rests on GapPairs, not on PatternUpperBound (the pair bound already has the square of the logarithm), and the pattern need not be admissible.
- Lean: `summable_of_count_bound_rpow`, `pattern_count_bound`, `pattern_reciprocal_summable` (with `position_count`, `reciprocal_of`, `fits`)
- Rests on: `GapPairs`
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub Actions build, 2026-11-15).

### 78. `GermainReciprocals` — the Sophie Germain primes' reciprocals add up to a finite total
Primes p with 2p + 1 also prime number at most a constant times N over log N squared from some start on, so the sum of their reciprocals is finite. The pattern of the forms n and 2n + 1: every odd wheel blocks two different positions (0, and half of the wheel minus one), so the bad factor of PatternUpperBound is 1; the sum then follows from the general fact of PatternReciprocals. As proved, differs from the plan: no arrow from LinearForms (the pattern is written directly in BadWheels' encoding).
- Lean: `germain_count_le`, `germain_reciprocal_summable` (with `germain`)
- Rests on: `PatternUpperBound`, `BadWheels`, `PatternReciprocals`
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub Actions build, 2026-11-15).

### 79. `BrunSharp` — Brun's twin bound with log log squared
Twin prime pairs up to N number at most a constant times N times (log log N over log N) squared, from some point on (constant 515). The wheels are those below e to the (log N over 16 log log N), that is up to N to the one over 16 log log N, and inclusion-exclusion stops after about 8 log log N wheels. Then the product of one minus each twin share is at most 512 (log log N over log N) squared, and the truncation error, the sieve's error term and the small positions are each at most N over log N squared. Ford Section 1.11.1, Brun's 1919 bound. As proved, differs from the plan: rests on BrunAnalytic's twin product bound and MertensSecond instead of ShareAsymptotics; the stopping point is about 8 log log N, the same size as the planned 4 log(1/V(z)).
- Lean: `twin_count_loglog`; joined to the PNT+ outside claim as `twin_count_loglog_of_mertens_second`
- Rests on: `BrunTwinBound`, `BrunTruncation`, `BrunAnalytic`, `MertensSecond`
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub Actions build, 2026-12-26).

### 80. `RomanoffTheorem` — a positive share of numbers are a prime plus a power of 2
A positive proportion of positive integers can be written as a prime plus a power of 2 (Romanoff 1934). The proof bounds the second moment with the prime-pair bound at gaps that are differences of powers of 2.
- Lean (planned): `romanoff_positive_density`
- Rests on: `GapPairs`
- Scope: Tier 3: needs the average of the gap factor over differences of powers of 2.
- Status: Planned

### 81. `BrunTitchmarshPNT` — primes in a short window (PNT+)
The number of primes in any window of a given length is at most twice the length over the logarithm of the sieve level, plus an error of the level times a power of its logarithm, proved with the Selberg sieve in PrimeNumberTheoremAnd (primesBetween_le). Windows only, not arithmetic progressions. The statement and the definition primesBetween are copied here word for word as a named hypothesis.
- Lean (outside claim): `primes_between_le` (with `primesBetween`), word for word from PNT+ at commit 127b50e
- Rests on: Mathlib only
- Status: Outside source, proved in Lean in PrimeNumberTheoremAnd (no sorry, no axiom by text search); taken as a named hypothesis.

### 82. `RailBrunTitchmarsh` — how many primes one column can hold in a window
Each column, 6n-1 or 6n+1, holds at most about the window's length over the logarithm of five sixths of that length primes in any window, uniformly in where the window sits (Brun-Titchmarsh with modulus 6, constant 2 of Montgomery and Vaughan). A first, weaker form follows at once from the window bound for all primes. As proved, differs from the plan: only the first, weaker form is proved: the primes of one column in a window are among the window's primes, so PNT+'s window bound (twice the length over the logarithm of the sieve level, plus an error) bounds each column. The sharper bound for one column (about the length over the logarithm of five sixths of it, a Selberg sieve for the modulus 6) is not proved and stays planned. The column is any remainder on division by 6, not only 5 and 1; Wheel6 is not used, so the planned arrow from it is not drawn.
- Lean: `column_window_le_all`, `column_window_weak`; joined to the PNT+ outside claim as `column_window_weak_of_pnt_plus`; still planned: `column_window_bound`
- Rests on: `BrunTitchmarshPNT`
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub Actions build, 2026-11-09). The sharper column bound still planned.

### 83. `BuchstabIdentity` — adding one wheel, counted by the first wheel that blocks
The survivors of the wheels up to a larger prime equal the survivors of the wheels up to a smaller one, minus, for each wheel in between, the positions it is the first to block. With the plain pattern this is Legendre's recurrence for phi(x, a): bringing in the next wheel removes the survivors of the earlier wheels among the multiples of the new prime. Buchstab's identity, Ford Lemma 3.8. As proved: matches the plan (all three claims, for any finite sets of prime wheels). Added 2026-12-27: the same identities with a weight on every position and a fixed factor d (each survivor n contributes the weight on d times n), Legendre's identity in that form, and Buchstab's identity applied any number of times.
- Lean: `legendre_phi_recurrence`, `buchstab_identity`, `buchstab_product_identity`; weighted (added 2026-12-27): `weighted_legendre_recurrence`, `weighted_legendre`, `weighted_buchstab`, `weighted_buchstab_iterate` (with `weighted_survivors`)
- Rests on: Mathlib only
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub Actions build, 2026-11-08; weighted claims 2026-12-27).
- Related outside work: Tau Ceti's PrimeDetectingSieves roadmap §§0.1–0.2 states the weighted identities for sifting by all primes below a level; an independent Lean proof is in open Tau Ceti pull request #69635. The weighted claims here hold for any finite sets of prime wheels.

### 84. `FundamentalLemma` — the survivor count matches its share while the wheels stay small
If the largest wheel is the level of distribution to the power one over a large number s, the survivors of any pattern equal the total times the survivor share, up to a relative error of e to minus s log s, plus remainders. This is why exact wheel shares predict counts for small wheels and fail at the square root. The fundamental lemma of sieve theory, Ford Theorem 3.6.
- Lean (planned): `fundamental_lemma`
- Rests on: `BrunHooley`
- Scope: Tier 3.
- Status: Planned

### 85. `LowerBoundSieve` — twin columns with few prime factors
A lower-bound sieve: with the wheels up to a small power of N, the survivors are at least a fixed positive fraction of the total times the share, minus remainders. Consequence: at least a constant times N over log N squared positions have both 6n-1 and 6n+1 with at most 7 prime factors each. Ford Theorems 3.2-3.3 and Section 1.7.2.
- Lean (planned): `lower_sieve`, `twin_columns_almost_prime`
- Rests on: `BrunHooley`
- Scope: Tier 3.
- Status: Planned

### 86. `PetiteSieve` — an exact asymptotic for patterns of small dimension
When each wheel blocks only a small share on average, the survivor count is asymptotic to the total times the share, even with the wheels up to a fixed power of the range. Proved from Buchstab's identity and the fundamental lemma. Ford Theorem 3.9.
- Lean (planned): `petite_sieve`
- Rests on: `BuchstabIdentity`, `FundamentalLemma`
- Scope: Tier 3.
- Status: Planned

### 87. `SelbergTwinRails` — Selberg's bound for the twin columns
The wheels from 5 up form a Selberg sieve problem for the twin columns: the numbers m(m + 2) for m from 1 to N, each wheel's share 2 over the wheel; the wheels 2 and 3 are left out, since the sieve needs every share strictly between 0 and 1. Built (2026-11-09): for any level y at least 1, the survivors of the twin columns among 1 to N number at most N over Selberg's twin sum (over the divisors l of the wheel product with l² at most y, the product of 2/(p − 2) over the prime factors of l), plus, over the divisors d up to y, 6 to the number of prime factors of d. The 6 is Selberg's 3 per prime factor times `BrunTwinCount`'s error of 2 per prime factor. Built (2026-11-09): the twin sum grows like log² of the level (after Ford Theorem 4.4): for y at least 6⁴ and below the square of the cut-off, the twin sum is at least (log y − 4 log 6)² / 576. Route: adding a wheel q splits the twin sum into the sets without q plus 2/(q − 2) times the sets without q up to M/q; the smooth sum (2 to the number of prime factors of n over n, n built from the wheels) splits the same way with 2/q, and (2/q)(1 + 2/(q − 2)) = 2/(q − 2), so induction on the wheels puts the twin sum above the smooth sum; that is at least the square of the sum of 1/a over a up to y^(1/4) prime to 6, and the numbers 6k + 1 give (1/6) log. The constant is crude. Built (2026-11-09): from N at least 5184⁸ on, at most 40000 N / log² N twin prime pairs up to N (`selberg_twin_bound`): level t², cut-off t² + 1, t the eighth root of N; each error term 6^ω(d) is at most d² since every wheel is at least 5, so the error is at most t⁶ ≤ 64 N / log² N. The right order, against Brun's N / log^(3/2) N; the constant is crude. Built (2026-11-09): the same at any gap h > 0 (`selberg_gap_bound`) and for Goldbach pairs (`selberg_goldbach_bound`): at most 40000 times the product over the primes p ≥ 5 dividing h (or N) of p/(p − 2), times N / log² N, from N ≥ 5184⁸. The sieve is on m(m + c), with the wheels dividing c left out; leaving them out costs at most that product (split the sets of wheels by the left-out part). Goldbach pairs are the shift c = (Q − 1)N, Q the product of the wheels not dividing N, counted from the smaller member. Rests also on `BrunTwinCount.shift_multiples_count` (the multiples count of m(m + c), built the same day). Next: the constant four times the twin-prime constant (Ford Theorem 4.5).
- Lean: `selberg_twin_columns_bound`, `twin_selberg_sum_lower`, `selberg_twin_bound`, `selberg_gap_bound`, `selberg_goldbach_bound`
- Rests on: `SelbergBound`, `BrunTwinCount` (built); planned also `TwinConstant`, `ShareAsymptotics`
- Status: Partly built. `selberg_twin_columns_bound` proved; `#print axioms` shows only the standard three (GitHub Actions build, 2026-11-09). The rest planned.

### 88. `ParityBarrier` — Selberg's parity example
The numbers with an even and with an odd count of prime factors have the same sieve data: the multiples of every product of wheels split evenly between the two sets, to within a vanishing error. Yet with the wheels up to the square root one set keeps only 1 and the other keeps about all the primes. So wheel densities alone cannot tell primes from products of two primes; beating parity needs an ingredient that breaks this example. Ford Sections 1.7.4 and 4.2.
- Lean (planned): `liouville_sets_same_shares`, `liouville_sets_differ`
- Rests on: `PrimeNumberTheorem`
- Scope: Tier 3: needs the Liouville sum to be small compared with x, which is equivalent to the prime number theorem.
- Status: Planned

### 89. `PolynomialPatterns` — polynomial patterns: admissibility and the Bateman-Horn conjecture
For polynomial patterns such as n^2 + 1, a wheel blocks the roots of the polynomials on that wheel, and admissibility asks that no wheel be fully blocked. Stated: the Bateman-Horn conjecture as a named hypothesis, with the step that it gives infinitely many primes of the form n^2 + 1 (Landau's fourth problem). The constant's convergence for n^2 + 1 depends on how primes split between remainders 1 and 3 on division by 4, so it also enters as a hypothesis. As proved, differs from the plan: the Bateman-Horn conjecture is stated for the single polynomial n^2 + 1 (bateman_horn_sq_add_one), not for general polynomial patterns; the general statement stays planned. The convergence of its constant (sq_add_one_constant_converges, with the limit positive) is a known theorem, not an open conjecture, but it is not proved here, so it is taken as a hypothesis as planned. The finite check needs that no prime divides every coefficient of any polynomial, and checks the wheels up to the total degree. The step does not use the Admissibility node, so the planned arrow from it is not drawn. The counts of blocked positions for n^2 + 1 on every wheel (1, none, or 2) are not stated; only the wheel 2 is needed for admissibility.
- Lean: `poly_admissible_iff`, `sq_add_one_admissible`, `landau_of_bateman_horn` (with `poly_blocked`, `poly_admissible`, `coeffs_coprime`, `sq_add_one_count`, `sq_add_one_partial`); still planned: the general `bateman_horn_conjecture`
- Rests on: Mathlib only
- Open inputs: `sq_add_one_constant_converges` (a known theorem, not proved here), `bateman_horn_sq_add_one`
- Status: Conditional. Proved; `#print axioms` shows only the standard three (GitHub Actions build, 2026-11-09); the Landau step takes the two inputs as hypotheses.

---

## Candidates from Ford Ch. 5-9 and other lecture notes (added 2026-11-08)

Planned nodes scoped from the later chapters of Ford's notes and from the other lecture
notes listed below. Each is a dashed node on [`GRAPH.md`](../GRAPH.md). Search-only check
for existing Lean; confirm with Loogle before starting.

### 90. `SmoothNumbers` — numbers built only from the wheels
The numbers up to x whose prime factors are all wheels up to y. Rankin's bound: their count is at most x to a power alpha times the product over the wheels of one over one minus the wheel to the minus alpha, for any alpha between 0 and 1; at alpha = 1 that product is the reciprocal of the survivor share. A lower bound counts the products of the wheels directly, and a Buchstab-type identity removes the largest wheel. Ford Chapter 5. As proved, differs from the plan: the wheels may be any finite set of primes, not only all primes up to y. Rankin's bound holds for every positive alpha, not only alpha between 0 and 1. The lower bound is weaker than Ford's: it counts only products of distinct wheels, at most u of them where y to the u is at most x, whereas Ford counts products with repetition.
- Lean: `rankin_upper`, `smooth_count_lower` (products of at most u distinct wheels), `smooth_buchstab` (with `smooth_upto`)
- Rests on: Mathlib only
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub Actions build, 2026-11-08).

### 91. `RandomRotation` — rotating every wheel at random
Turn each wheel to a position chosen uniformly at random, independently. The chance that every member of a given finite set of positions survives equals the product over the wheels of one minus the number of distinct positions the set occupies on that wheel over the wheel size: exactly the pattern's survivor share. By the Chinese Remainder Theorem each choice of rotations is a shift of the whole cycle, so this is a count of shifts. The random-sieve model of Banks, Ford and Tao and the starting point of the large-gap construction (Ford Lemma 8.4). As proved: matches the plan; the survival share is stated for the wheels below the limit, as the share of the cycle surviving the pattern.
- Lean: `rotation_is_shift`, `random_rotation_survival`
- Rests on: `CRT`, `SurvivorCount`
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub Actions build, 2026-11-08).

### 92. `ErdosSmallGaps` — some prime gaps are well below average
There is a fixed positive c such that, past any starting point, some prime p has its next prime closer than (1 - c) log p: infinitely often a gap between consecutive primes is below a fixed fraction of the average gap (Erdős 1940; Ford Theorem 7.1). Proof following Erdős' band argument, with Selberg's pair bound in place of his Brun-type bound and the second moment of the pair factor in place of his average: among the primes between X and 2X, if every next prime were at least (1 - c) log X away, the gaps would add up to more than X unless many fell in the narrow band of sizes from (1 - c) log X to (1 + c) log 2X; Selberg's pair bound, added over that band with the second moment of the pair factor, shows few do. Because the band is narrow, the crude constant 40000 in the pair bound is enough. As proved, differs from the plan: one claim instead of two (the conditional small_gap_step is folded into the proof); rests on Schnirelmann's second moment of the pair factor instead of an average of the gap constant; c is explicit but tiny (the square of 1/(4000000 (C + 3)), C the second-moment constant), not 1/8.
- Lean: `erdos_small_gaps`; joined to the PNT+ outside claim as `erdos_small_gaps_of_pnt`
- Rests on: `PrimeNumberTheorem`, `SelbergTwinRails`, `Schnirelmann`
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub Actions build, 2026-12-26).

### 93. `SmallWheelSurvivors` — survivors match the share with the wheels up to log x
With the wheels up to about log x, the numbers up to x surviving every wheel number e to minus Euler's constant times x over the logarithm of the largest wheel, asymptotically. The proof is Legendre's exact identity, whose 2 to the number of wheels error terms are small in this range, plus Mertens' third theorem. Heath-Brown, Corollary 1.2. As proved, differs from the plan: the wheels are the primes up to the integer part of log x, and the limit is stated with log log x in place of the logarithm of the largest wheel (the same limit, since that wheel is about log x). Legendre's error bound (at most 2 to the number of wheels) is added as its own claim, legendre_error.
- Lean: `legendre_error`, `small_wheel_survivors`; joined to the PNT+ outside claim as `small_wheel_survivors_of_mertens_third`
- Rests on: `BrunPureSieve`, `MertensThird`
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub Actions build, 2026-11-08).

### 94. `SieveDataLimits` — what the multiple counts alone can decide
Knowing only how many numbers each product of wheels divides pins the survivor count to an interval, not a value; the best upper and lower bounds are linear programs whose duals are the upper and lower sieves. Worked case: if 100 numbers have 60 even and 10 divisible by 3, the numbers coprime to 6 are between 30 and 40, and both ends occur. Tao, 254A Notes 4 (Theorem 5, Exercises 4 and 8). As proved, differs from the plan: the worked case is proved in full (both bounds for every set with that data, and two explicit sets of 100 numbers reaching 30 and 40). Of the duality, only the weak half is proved: every upper sieve bounds the survivors from above and every lower sieve from below, for any wheels (not only primes) and any family of known multiple counts. The strong half, that the best sieve reaches the best possible bound (linear-programming duality), is not proved and stays planned.
- Lean: `two_three_bounds`, `two_three_ends`, `upper_sieve_bound`, `lower_sieve_bound` (with `survive_two_three`, `multiple_count`, `survivors_in`); still planned: `sieve_duality` (strong half)
- Rests on: Mathlib only
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub Actions build, 2026-11-09). Strong duality still planned.

### 95. `LargerSieve` — Gallagher's larger sieve: when each wheel leaves few positions
If a set of numbers in a window of length N occupies g(q) positions on each wheel q (any finite set of wheel sizes; only prime powers carry weight), then its size is at most the sum of Λ(q) minus log N, over the sum of Λ(q)/g(q) minus log N, whenever the denominator is positive; Λ(q) is the von Mangoldt weight. So when every wheel leaves at most G positions open, the bound approaches G from above as the total weight grows. Elementary: counting pairs that agree on a wheel. Gallagher 1971. As proved: matches the plan, with the von Mangoldt weight (log of the prime for a prime power, 0 otherwise) on any finite set of wheel sizes.
- Lean: `larger_sieve`, `larger_sieve_few` (with `classes`)
- Rests on: Mathlib only
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub Actions build, 2026-11-08).

### 96. `ArithmeticLargeSieve` — the large sieve: many blocked positions on every wheel
If every wheel p up to X blocks f(p) positions, the survivors in a window of length N number at most (square root of N plus X) squared over Q, where Q sums, over squarefree products of the wheels up to X, the product of f(p) over p minus f(p). Q is the same sum as Selberg's J. Montgomery's arithmetic large sieve, from the analytic large sieve inequality.
- Lean (planned): `analytic_large_sieve`, `arithmetic_large_sieve`
- Rests on: Mathlib only
- Scope: Tier 3: the analytic inequality needs exponential sums and Fourier analysis on the circle.
- Status: Planned

### 97. `Schnirelmann` — every number is a sum of boundedly many primes
There is a number c such that every number from 2 on is a sum of at most c primes (Schnirelmann 1930). The wheels enter through Selberg's upper bound for the Goldbach pairs of a number, which carries a factor for the wheels from 5 up that divide the number. Proved: the Goldbach pair counts up to twice N total at least the square of the number of primes up to N; the square of the Selberg factor, added over the numbers up to N, is at most a constant times N; from some point on the squares of the Goldbach pair counts up to N, times the fourth power of log N, total at most a constant times N cubed; the numbers that are 0, 1 or a sum of two primes have positive Schnirelmann density (Cauchy-Schwarz, with Chebyshev's lower bound from Mathlib); Schnirelmann's inequality (the density of a sumset is at least the sum of the densities minus their product); the basis theorem; and Schnirelmann's theorem. As proved, differs from the plan: the node rests on SelbergTwinRails, not on GapPairs (the factor of SelbergTwinRails is averaged directly, which avoids the totient); the constant c is not made explicit; Schnirelmann's inequality and basis theorem are proved here because Mathlib has the density but not the inequality.
- Sources: [Odlyzko, Sieve Methods (1971), Theorem 3.21](https://thesis.library.caltech.edu/8060/1/Odlyzko_am_1971.pdf); [Schnirelmann density](https://en.wikipedia.org/wiki/Schnirelmann_density); Mathlib `Combinatorics/Schnirelmann.lean` and `NumberTheory/Chebyshev.lean`
- Lean: `goldbach_first_moment`, `pair_factor_second_moment`, `goldbach_second_moment`, `prime_pair_sums_density`, `schnirelmann_inequality`, `schnirelmann_basis`, `schnirelmann_bounded_sum` (with `prime_pair_sums`, `fold_sum`)
- Rests on: `SelbergTwinRails`
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub Actions build, 2026-11-14).

### 98. `MaierMatrix` — short windows with too many and too few primes
Maier's matrix: rows are windows of length (log x) to a power A, columns are the positions coprime to a product P of wheels from a middle range. Counting primes by rows and by columns must agree, but the number of columns differs from the length times the share of P by a factor that oscillates (the Buchstab function minus e to minus Euler's constant). So some windows hold noticeably more primes than average and some fewer. The column count is finite and wheel-native; the prime counts in progressions modulo P are cited. As proved, differs from the plan: the double count is proved, plus an added claim, maier_row_count: from the first row on, a row's prime entries are exactly the primes of its window. Maier's theorem itself (maier_irregularity) is cited from Maier 1985, not proved, as planned. The oscillation of the column count (Buchstab's identity for the wheels of a middle range, Soundararajan's Exercise 11) is not stated, so the planned arrows from SpreadBounds and BuchstabIdentity are not drawn.
- Lean: `maier_column_identity`, `maier_row_count`; cited: `maier_irregularity` (Maier 1985, Theorem 1)
- Rests on: Mathlib only
- Status: Built. The double count and row count proved (standard three axioms, 2026-11-09); Maier's theorem cited from the paper, not proved in Lean.

### 99. `GallagherLocal` — one wheel's correction averages to 1
For a single wheel, its correction factor for a pattern of k offsets (one minus the occupied positions over the wheel, divided by one minus one over the wheel to the k), averaged over all patterns of k distinct offsets up to h, tends to 1 as h grows. This is the one-wheel step of Gallagher's theorem, which GallagherAverage currently cites. As proved, differs from the plan: the offsets run below h (0 to h - 1) rather than up to h, and at least one offset is required; the proof needs only Mathlib, so the planned arrow from SingularSeries is not drawn.
- Lean: `one_wheel_average` (with `one_wheel_factor`)
- Rests on: Mathlib only (uses the vocabulary's blocked count `w`)
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub Actions build, 2026-11-08).

### 100. `ChenWeights` — Chen's weights for numbers with at most two prime factors
For numbers between x to the 2/3 and x, being prime or a product of two primes is at least one, minus half the count of primes up to the cube root dividing it, minus half the count of its factorizations into three primes with only the first below the cube root, minus half the count of small primes whose square divides it. A finite inequality on factorizations; the weight Chen's theorem sieves with. Tao, Supplement 5, Lemma 11. As proved, differs from the plan: stated with a cutoff y in place of the cube root of x (wheels are the primes below y), and for every number from 1 up to just below y cubed, a wider range than Tao's numbers between x to the 2/3 and x; the weight is at most 1 when the number has at most two prime factors and at most 0 otherwise.
- Lean: `chen_weight_le` (with `small_factors`, `small_square_factors`, `chen_triples`); stated for every number from 1 up to just below the cube of the cutoff
- Rests on: Mathlib only
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub Actions build, 2026-11-08).

### 101. `SelbergBound` — Selberg's upper bound sieve
For a sieve problem in Mathlib's form (a weighted finite set, the product of the wheels to sift by, a multiplicative share strictly between 0 and 1 at each wheel, a total mass X, and a level), Selberg's Λ² weights give: the sifted sum is at most X over Selberg's bounding sum, plus, over the divisors d of the wheel product up to the level, 3 to the number of prime factors of d times the size of the error at d. Mathlib sets the problem up and diagonalises the main term but stops before the bound; the proof here is Arend Mellendijk's from PrimeNumberTheoremAnd (`selberg_bound_simple`), ported into `RNSSolutions/SelbergBound/` so this repository's build checks it (three small changes for current Mathlib, each noted in its file). The engine for `SelbergTwinRails`.
- Sources: [PrimeNumberTheoremAnd, Sieve/Selberg.lean](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/127b50e33f6033e2147921167a117af96d9ba4ea/PrimeNumberTheoremAnd/Mathlib/NumberTheory/Sieve/Selberg.lean) — the Lean proof, ported; Ford, Sieve Methods, Theorem 4.1; Heath-Brown, Lectures on sieves
- Lean: `selberg_bound`, `bounding_sum_pos`
- Rests on: Mathlib only
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub Actions build, 2026-11-09).

### 102. `PigeonholeWheel` — one pigeon per wheel
When a new wheel joins, each surviving position has one copy in the longer cycle for every slot of the new wheel. No two copies share a slot, so by pigeonhole every slot receives exactly one copy: one copy is closed (the pigeon) and the others, one fewer than the wheel size, stay open (the holes). Starting from the two open positions of wheels 2 and 3 (the 6n+1 and 6n-1 positions), two survivors are carried through every further wheel; if every prime were a wheel only position 1 would be open, so the primes never run out. A third proof of the theorem in `Infinitude`, related to the proofs through Euler's totient function.
- Sources: [Euclid, Elements IX.20](https://mathcs.clarku.edu/~djoyce/elements/bookIX/propIX20.html); [Meštrović, survey of the proofs](https://arxiv.org/abs/1202.3670)
- Lean: `one_closed_copy`, `open_copies`, `two_survivors_persist`, `pigeonhole_primes_unbounded` (with `lift_slot`, `survives`)
- Rests on: Vocabulary only
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub Actions build, 2026-11-10).

### 103. `BrocardWindow` — where every wheel's marks fall between two prime squares
The window is the numbers strictly between a base prime's square and the next prime's square. A wheel at a given distance below the base prime marks the window at steps 1, 2, 3 and so on; each mark is the square of the base prime plus the step, minus the square of the distance plus the step (a difference of two squares). The mark is inside the window exactly when twice the step times the wheel lies between the distance squared and the distance squared plus the window length. Two different wheels share a slot only at a multiple of their product with a remaining factor of at least 5, so two wheels whose product is at least a fifth of the next prime's square never share a slot. A wheel whose cube reaches the next prime's square makes a new mark only when its row is prime; one whose fourth power reaches it, only when its row is a prime or a product of two primes. Nothing here proves Brocard's conjecture; the arrangement by distance and step is original (2026-11-14), the identities are classical.
- Sources: [Brocard's conjecture](https://en.wikipedia.org/wiki/Brocard%27s_conjecture); [Fermat's factorization method](https://en.wikipedia.org/wiki/Fermat%27s_factorization_method); [Legendre sieve](https://en.wikipedia.org/wiki/Legendre_sieve); Ford, Sieve Methods, Lemma 3.8; [Baker, Harman, Pintz (2001)](https://doi.org/10.1112/plms/83.3.532)
- Lean: `mark_formula`, `mark_in_window_iff`, `collision_product`, `collision_cofactor`, `no_collision_large_product`, `large_wheel_row`, `middle_wheel_row`
- Rests on: Mathlib only
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub Actions build, 2026-11-14).

### 104. `BrocardPrediction` — the cycling-only count of primes between two prime squares
The window is the numbers strictly between a base prime's square and the next prime's square; the slots are the window numbers on the 6n-1 and 6n+1 tracks; the wheels are the primes from 5 up. Proved: the slots a wheel is the first to block number an alternating sum, over the sets of smaller wheels, of the shared slots of the wheel and the set (Legendre's formula in collision-rule form, for any window); the primes of the window plus the first-blocked slots of every wheel up to the base prime are exactly the slots; the cycling-only count (each shared-slot count replaced by the window length over three times the product, products longer than the window dropped) equals a third of the window length times (one, minus the reciprocals of the primes above the base prime up to the window length, minus a Möbius sum on the tracks), whenever the window length is from the base prime up to five times the base prime plus four; and for twin primes the prediction is a third of the window length times (the reciprocal sum plus the Möbius sum), minus one. As proved, differs from the plan: only Mathlib is used, so the planned arrow from `BrocardWindow` is not drawn; the twin prediction takes a third of the window length minus one as the number of slots (checked numerically, not a Lean claim); the size of the prediction with explicit constants is not proved and stays planned (re-derived 2026-12-08: the route through Ramaré's coprime Möbius bound is too weak; a working route needs a base prime of about one million on, see `BROCARD_NOTES.md`, "The size of the prediction"). Tested against all 2,992 twin windows with base prime from 11 to 300,000: the prediction is below the true count of primes from base 59 on (see `BROCARD_NOTES.md`). That the true count stays near the prediction in every window is open.
- Sources: [Legendre sieve](https://en.wikipedia.org/wiki/Legendre_sieve); for the planned size: Rosser and Schoenfeld (1962), Theorem 5; Ramaré's bound as recorded in [Helfgott, arXiv 1501.05438](https://arxiv.org/abs/1501.05438); [Ramaré and Zuniga-Alterman, arXiv 2408.05969](https://arxiv.org/abs/2408.05969)
- Lean: `window_exact_count`, `window_prime_count`, `cycling_blocked_closed_form`, `twin_prediction_closed_form` (with `wheels_below`, `shared_slots`, `first_blocked`, `cycling_blocked`, `prime_reciprocals`, `moebius_sum`, `twin_prediction`); still planned: `cycling_prediction_size`
- Rests on: Mathlib only
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub Actions build, 2026-11-14). The size of the prediction still planned.

### 105. `EulerFactorZeros` — one wheel's Euler factor, and why two wheels never share a zero
Each prime wheel's Euler factor, one minus the prime to the power minus s, vanishes exactly at the whole multiples of 2πi over the logarithm of the prime: the wheel's period on the logarithmic scale. No whole multiple of the logarithm of one prime equals a whole multiple of the logarithm of another, except zero (unique factorization, the analytic face of the Chinese Remainder Theorem), so two different wheels' Euler factors share only the zero at s = 0. The case of the rationals of Theorem 1.7.1.1 (1) and (3) in A. M. Masullo, *The Music of the Primes* (preprint, 2026).
- Lean: `euler_factor_zeros_holds`, `log_periods_independent_holds`, `euler_factor_common_zero_holds` (`RNSSolutions/EulerFactorZeros.lean`)
- Rests on: Mathlib only (related: `CRT`, `OrbitalTrace`)
- Status: Clean (GitHub Actions build, 2026-11-21)

### 106. `OrbitalTrace` — the trace on one wheel's loop, and why it vanishes below the wheel
Scaling by a number above 1 (for a prime wheel, the prime) turns the positive numbers into a loop. The trace of a test function on the loop, the sum of its Mellin transform at the evenly spaced points 2πi m over the loop's length, equals the loop's length times the sum of the test function at every power of the scaling number (Poisson summation, rescaled from Mathlib's loop of length 1). So a test function vanishing outside the open interval from 1 to the scaling number has trace zero. Stated in the logarithmic coordinate, where the Mellin transform is a Fourier transform, for test functions whose logarithmic form is a Schwartz function. The toy example of §1.2.8 in Masullo's preprint, his model for why all but finitely many orbital traces vanish.
- Lean: `orbital_trace_poisson_holds`, `orbital_trace_vanishes_holds` (`RNSSolutions/OrbitalTrace.lean`)
- Rests on: Mathlib only (related: `EulerFactorZeros`)
- Status: Clean (GitHub Actions build, 2026-11-21)

### 107. `UnitSquares24` — 24 is the largest cycle on which every open position squares to 1
On a cycle of a given length, every open position (one sharing no factor with the length) squares to 1 exactly when the length divides 24; so every prime from 5 on squares to one more than a multiple of 24. In number-field language, w₂ of the rationals is 24. Classical.
- Sources: [Carmichael function](https://en.wikipedia.org/wiki/Carmichael_function); [Birch–Tate conjecture, Encyclopedia of Mathematics](https://encyclopediaofmath.org/wiki/Birch–Tate_conjecture)
- Lean: `units_square_one_iff_holds`, `prime_sq_mod_24_holds` (`RNSSolutions/UnitSquares24.lean`)
- Rests on: Mathlib only (related: `CRT`, `BrocardWindowLength`)
- Status: Clean (GitHub Actions build, 2026-11-22)

### 108. `BrocardWindowLength` — the window between two prime squares from 5 on is a multiple of 24
For primes from 5 on, the larger square minus the smaller is a multiple of 24; for primes from 3 on, it is at least four times the smaller prime plus 4. For consecutive primes this is the Brocard window. Elementary; it measures the window and says nothing yet about how the wheels block it.
- Sources: [Brocard's conjecture](https://en.wikipedia.org/wiki/Brocard%27s_conjecture)
- Lean: `window_length_mod_24` (step, assembled), `window_length_lower_holds` (`RNSSolutions/BrocardWindowLength.lean`)
- Rests on: `UnitSquares24`
- Status: Clean (GitHub Actions build, 2026-11-22)

### 109. `QuadraticCharSum` — on one wheel, the residue character of a pair pattern adds up to −1
On an odd prime wheel, the quadratic character of the product of a position's distances to two different offsets adds up to −1 around the wheel; to the wheel size minus 1 when the offsets coincide; and to −1 for any quadratic with nonzero discriminant. The exact degree-two case of Hasse and Weil, proved through Mathlib's Jacobi sums. Classical.
- Sources: [Kopparty, The Weil bounds (Rutgers notes)](https://sites.math.rutgers.edu/~sk1233/courses/finitefields-F13/weil.pdf); [Jacobi sum](https://en.wikipedia.org/wiki/Jacobi_sum)
- Lean: `pair_char_sum_distinct_holds`, `pair_char_sum_equal_holds`, `quadratic_char_sum_holds` (`RNSSolutions/QuadraticCharSum.lean`)
- Rests on: Mathlib only (related: `StepanovWeil`, `SurvivorCount`, `PolynomialPatterns`)
- Status: Clean (GitHub Actions build, 2026-11-22)

### 110. `HasseCurve` — three consecutive positions, and Hasse's bound for y² = x³ − x
The product of three consecutive positions is x³ − x after a shift, so its character counts the points of y² = x³ − x on the wheel. On wheels of size 3 more than a multiple of 4 the character sum is 0 and the curve has exactly the wheel size many points. On every odd prime wheel the squared sum is at most four times the wheel size (Hasse, 1933), proved without Weil by Jacobsthal's method (1907): twisting by a square multiplies Jacobsthal's sum by a sign; the squares of all twisted sums add up to the wheel size times (the wheel size minus 1) times (1 plus the character of −1), from the two-offset sums of `QuadraticCharSum`; the twists by squares carry at most twice that. The earlier step from the cited Weil bound is kept as a second justification.
- Sources: [Hasse's theorem on elliptic curves](https://en.wikipedia.org/wiki/Hasse%27s_theorem_on_elliptic_curves); [Sutherland, MIT 18.783 Lecture 7](https://math.mit.edu/classes/18.783/2025/LectureNotes7.pdf); [Paley and the Paley graphs, §3 (arXiv:1702.00285)](https://arxiv.org/abs/1702.00285); [Jacobsthal identity for Q(√−2) (arXiv:1110.5815)](https://arxiv.org/abs/1110.5815)
- Lean: `three_consecutive_sum_zero_holds`, `three_consecutive_point_count` (assembled), `jacobsthal_twist_holds`, `jacobsthal_second_moment` (assembled), `hasse_bound_holds` (assembled); also `hasse_bound_of_weil` (the older route, conditional on the cited Weil bound)
- Rests on: `QuadraticCharSum` (related: `StepanovWeil`)
- Status: Clean (GitHub Actions build, 2026-11-22). Hasse's bound for this curve is now unconditional.

### 111. `StepanovWeil` — the square-root bound for the residue character of any pattern (cited)
For an offset pattern with no two members on the same position of an odd prime wheel, the squared character sum of the product of distances is at most (pattern size − 1)² times the wheel size. Weil (1948); elementary proof by Stepanov (1969), in Schmidt's form. Cited, not proved in Lean; a Lean proof by Stepanov's method is the future work. Checked numerically on 2026-11-22 (every pattern of up to 3 offsets, 4 below 40, on every odd prime wheel below 120).
- Sources: [Kopparty, The Weil bounds](https://sites.math.rutgers.edu/~sk1233/courses/finitefields-F13/weil.pdf); [arXiv 2610.36727, §18.23](https://arxiv.org/abs/2610.36727)
- Lean: `weil_pattern_bound` (statement only)
- Rests on: nothing (cited)
- Status: Cited.

### 112. `VonKochBound` — the Riemann hypothesis as an error term, against the Brocard window
Von Koch (1901): on the Riemann hypothesis, the prime count is within a constant times √x log x of the logarithmic integral (cited; the Riemann hypothesis is now proved in Lean by Alpöge, 2026, see `AlpogeRH`). Proved: past e⁴, √x log x exceeds four times √x, the guaranteed Brocard window length in the same units. This compares sizes only; it does not show that the Riemann hypothesis fails to imply Brocard.
- Sources: [Riemann hypothesis](https://en.wikipedia.org/wiki/Riemann_hypothesis); von Koch, Acta Math. 24 (1901)
- Lean: `von_koch_bound` (cited), `error_exceeds_window_holds` (`RNSSolutions/VonKochBound.lean`)
- Rests on: nothing (related: `PrimeNumberTheorem`, `BrocardWindowLength`, `GapConjectures`)
- Status: Size comparison clean (2026-11-22); von Koch's bound cited.

### 113. `BirchTateRational` — 24 times ζ(−1) is −2
ζ(−1) = −1/12 from Mathlib's Bernoulli values; the largest cycle on which every open position squares to 1 is 24 (`UnitSquares24`); and 24 times ζ(−1) is −2, the numerical side of the Birch–Tate formula for the rationals (K₂ of the integers has order 2; K₂ is not in Mathlib, so only the numbers are stated). The rational case, in numbers, of Deligne and Ribet's integrality of w₂ times ζ(−1).
- Sources: [Birch–Tate conjecture, Encyclopedia of Mathematics](https://encyclopediaofmath.org/wiki/Birch–Tate_conjecture); [Deligne and Ribet, Invent. Math. 59 (1980)](https://doi.org/10.1007/BF01453237)
- Lean: `zeta_neg_one_holds`, `w2_times_zeta` (assembled)
- Rests on: `UnitSquares24`
- Status: Clean (GitHub Actions build, 2026-11-22)

### Added 2026-11-22 to existing nodes
- `GapConjectures` gains `brocard_of_oppermann`: Oppermann's conjecture gives Brocard's (four primes, one from each of Oppermann's intervals at the smaller prime, the next number and the one after). Proved; Oppermann stays an open hypothesis.
- `KanoldBound` gains `progression_holds_survivor` and `add_wheel_stretch` (Kanold's Lemma 4, prime case): a progression whose step no wheel divides holds a survivor as often as consecutive stretches do, and one more prime wheel turns a guaranteed survivor in every stretch of a given length into one in every stretch of the new wheel times (that length minus 1), plus 2. Proved (2026-11-22). Kanold's bound itself stays cited: his proof needs Rosser's explicit prime estimates for the large wheels.
- Already in the network, so no new node: the local survivor counts and their product over the combined cycle (`SurvivorCount`); the Jacobsthal function as the largest survivor gap (`BlockingRuns`), its exact value for the wheels up to 13 (`GapCertificate`) and Kanold's bound of two to the number of wheels (`KanoldBound`, cited, still to be proved).

### Added to nodes 71-89
- `BadWheels` gains `divisors_pairwise_coprime` (Ford Lemma 7.7).
- `BuchstabIdentity` gains `buchstab_product_identity` (Tao, Notes 4, Exercise 13).
- `GapConstant` gains `goldbach_constant` (Tao, Supplement 4, Exercise 12).
- `SelbergTwinRails` gains `selberg_gap_bound`, `selberg_goldbach_bound` (Ford Thm 4.5; Heath-Brown Thms 3.1-3.2) and `survivor_reciprocal_lower` (Odlyzko Lemma 3.3).
- `BrunHooley` cites Tao, Notes 4 (Remark 12, Proposition 14).

### Read, nothing added
Reviewed 2026-11-08 and judged outside the RNS core or already covered:
- Ford Ch. 6 (shifted primes, Carmichael numbers, values of Euler's function): analytic, no wheel-native piece beyond the column facts already in `GapTracks`.
- Ford Ch. 7.2-7.4 (GPY, Maynard-Tao): covered by the outside source PrimeGapsLib via `PrimeGapsBridge`. Ch. 7.5-7.7 (Heath-Brown's difference sets, repeated values of phi and sigma): not wheel-native.
- Ford Ch. 8 (large gaps): covered by `BlockingRuns`, `LongGaps` and the new `RandomRotation`; Siegel-zero results (8.7) are outside the RNS.
- Ford Ch. 9 (Cramér and Granville models): heuristic; the wheel-native part is `RandomRotation`. Sections 9.3-9.4 are empty in the notes.
- Tao, Supplement 5 (linear sieve, Chen): beyond `ChenWeights` it needs Bombieri-Vinogradov and the beta sieve.
- Soundararajan, Lecture 2 (variance, Montgomery-Soundararajan moments): needs Hardy-Littlewood with error terms; conditional and analytic.
- Heath-Brown, Sections 4-6 (beta sieve, weighted sieve, Chen): Tier 4; revisit after `LowerBoundSieve`.
- Green, Oxford C3.8 notes: zeta-function route to the prime number theorem; its one sieve result (Theorem 10.1) is the window bound in `BrunTitchmarshPNT`.
- Granville, Bulletin AMS 2015, and Kedlaya, MIT 18.785 notes: Maynard-Tao expositions; covered by PrimeGapsLib. Kedlaya's Exercise 20.6.1 (the run after a primorial) is a case of `BlockingRuns`.
- Kontorovich, Rutgers notes: Brun's theorem and the Selberg sieve; covered by the Brun nodes and `SelbergTwinRails`.

---

## Leads for later (added 2026-11-18)

Found in a news and literature search on 2026-11-18. Nothing here is started, planned as a node, or drawn on the graph; each item says which existing node it would attach to. Unrefereed results are marked as such.

- **The tilted sieve, written up by hand.** T. Freiberg, *A tyro's approach to the tilted sieve: beyond the Erdős–Rankin bound* (2026-09-24), [arXiv 2609.28253](https://arxiv.org/abs/2609.28253). One residue class per wheel up to a limit covers a run longer than Rankin's, using only the prime number theorem, Mertens' sum of prime reciprocals and elementary probability. The construction fixes the small wheels at zero, turns the middle wheels to biased random positions, then covers the leftover survivors with reserve wheels. Closest to `BlockingRuns` (30), `RandomRotation` (91) and `LongGaps` (49); the most RNS-like route to a long-gap result found so far. The paper attributes the method to GPT-5.6 Sol and says its bound is weaker than the best known.
- **GPT-5.6 Sol's long-gap bound (August 2026), formalized by Alexeev.** Gains about a triple logarithm over the Ford–Green–Konyagin–Maynard–Tao record of 2018. Not refereed; the match between the manuscript and the Lean has not been independently reviewed. Links: [J. Lichtman's announcement](https://x.com/jdlichtman/status/2094040463443673227); [MathWorld, Prime Gaps](https://mathworld.wolfram.com/PrimeGaps.html); [Wikipedia, Cramér's conjecture](https://en.wikipedia.org/wiki/Cram%C3%A9r%27s_conjecture). Alexeev's Lean repository was not located; find it before citing. A second outside source for `LongGaps`, beside the OpenAI result already there.
- **Erdős Problem 687 is now stated in DeepMind's formal-conjectures.** [PR #6864](https://github.com/google-deepmind/formal-conjectures/pull/6864), merged 2026-10-17 (issue [#880](https://github.com/google-deepmind/formal-conjectures/issues/880)): the longest run starting at 1 coverable by one residue class per wheel up to a limit. This is the blocking-runs question; a bridge from `BlockingRuns` to their statement is a natural later step. DeepMind work is paused apart from Hardy–Littlewood (decision of 2026-11-10). Problem page: [erdosproblems.com/687](https://www.erdosproblems.com/687).
- **AlphaProof Nexus (Google DeepMind).** Paper [arXiv 2605.22763](https://arxiv.org/abs/2605.22763), published in Science (October 2026); Lean proofs at [google-deepmind/alphaproof-nexus-results](https://github.com/google-deepmind/alphaproof-nexus-results). It solved 9 of the 353 open Erdős problems it attempted and 44 OEIS conjectures. To check: whether any solved problem touches wheels, coverings or survivors, and its Lean for reusable patterns.
- **Almost primes between consecutive squares.** P. Campbell, [arXiv 2603.10356](https://arxiv.org/abs/2603.10356) (March 2026): every interval between consecutive squares holds a number with at most three prime factors, by computation up to 10^31 and an explicit linear sieve above. Related to `AlmostPrimeWindow` (60), `GapConjectures` (17) and `BrocardPrediction` (104).
- **Weakening Legendre.** M. Chamberland and A. Straub, [arXiv 2602.22502](https://arxiv.org/abs/2602.22502) (February 2026): on the Riemann hypothesis, primes lie between consecutive values of x to the power 2.25 and beyond. Conditional; would enter `GapConjectures` (17) only as a named hypothesis.
- **Jacobsthal's function: no new upper bound found.** A 2026 audit for Erdős Problem 970 found nothing improving Iwaniec's general upper bound ([report](https://erdosproblemaday.com/report/970)). Recheck before starting any Jacobsthal upper-bound work.

---

## Elliott-Halberstam family: primes in the columns of large cycles (added 2026-11-22)

Planned nodes scoped in a discussion of the Elliott-Halberstam conjecture in RNS terms. Each is on [`GRAPH.md`](../GRAPH.md) and the wheel as a dashed node in the new family "Primes in the columns of large cycles". Not yet in Lean. The analytic core (Bombieri-Vinogradov and everything past one half) rests on the large sieve, Kloosterman sums and Deligne's bounds, so it enters only as cited claims; the wheel-native pieces are `DenseDivisibility` and the definitions and `level_mono` in `LevelOfDistribution`.

### 114. `ProgressionPNT` — every width shares its primes equally among its survivor columns (cited)
For any fixed width, each survivor column's share of the primes tends to one over the number of survivor columns: the prime number theorem for arithmetic progressions (de la Vallée Poussin, 1896). Mathlib has only the infinitely-many form (`DirichletColumns`); PrimeNumberTheoremAnd is finishing the equal-share form. Check its status before citing and copy its statement word for word.
- Sources: [Prime number theorem for arithmetic progressions (Wikipedia)](https://en.wikipedia.org/wiki/Prime_number_theorem#Prime_number_theorem_for_arithmetic_progressions); [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd); [Zulip, PNT in AP (January 2026)](https://leanprover-community.github.io/archive/stream/423402-PrimeNumberTheorem+/topic/Prime.20number.20theorem.20in.20AP.html)
- Lean (planned): `progression_pnt`
- Rests on: nothing (related: `DirichletColumns`, `ColumnStructure`, `PrimeNumberTheorem`)
- Status: Planned (cited)

### 115. `DenseDivisibility` — a cycle built from small wheels splits into two factors of any size
A product of distinct wheels, each at most a bound, has a factor in every range from a target divided by the bound up to the target, so it splits into a factor near any wanted size times a cofactor. Polymath's dense divisibility; the property that lets smooth widths pass the square-root level in Zhang's method. Elementary: bring the wheels in one at a time, in any order; each grows the product by at most the bound.
- Sources: [Polymath, arXiv 1402.0811](https://arxiv.org/abs/1402.0811); [Zhang, Ann. of Math. 179 (2014)](https://doi.org/10.4007/annals.2014.179.3.7)
- Lean: `smooth_densely_divisible`, `densely_divisible_factor` (step from `smooth_densely_divisible`) (with `densely_divisible`) (`RNSSolutions/DenseDivisibility.lean`)
- Rests on: nothing (related: `SmoothNumbers`, `CRT`)
- Status: Done. Built on GitHub, standard axioms only (2026-12-08).

### 116. `LevelOfDistribution` — Bombieri-Vinogradov and the Elliott-Halberstam conjecture
Defines the worst column miss of one width and the level of distribution in RNS vocabulary; proves that a higher level gives every lower one. Cited: Bombieri-Vinogradov (level one half), Friedlander-Granville (the full width fails), the fixed-column record with weighted widths (Bombieri-Friedlander-Iwaniec 4/7, Maynard 3/5, Lichtman 66/107, Pascadi 5/8), Maynard's gaps of at most 12 on Elliott-Halberstam, Polymath8b's 6 on the generalized form, and Bombieri's asymptotic sieve (the full conjecture does not get past parity). Elliott-Halberstam itself is an open hypothesis, never claimed.
- Sources: [Elliott-Halberstam conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Elliott%E2%80%93Halberstam_conjecture); [Bombieri-Vinogradov theorem (Wikipedia)](https://en.wikipedia.org/wiki/Bombieri%E2%80%93Vinogradov_theorem); [Friedlander and Granville, Ann. of Math. 129 (1989)](https://annals.math.princeton.edu/1989/129-2/p04); [Bombieri, Friedlander and Iwaniec, Acta Math. 156 (1986)](https://doi.org/10.1007/BF02399204); [Maynard, arXiv 2006.07088](https://arxiv.org/abs/2006.07088); [Lichtman, arXiv 2309.08522](https://arxiv.org/abs/2309.08522); [Pascadi, arXiv 2505.00653](https://arxiv.org/abs/2505.00653); [Goldston, Pintz and Yıldırım, arXiv math/0508185](https://arxiv.org/abs/math/0508185); [Maynard, arXiv 1311.4600](https://arxiv.org/abs/1311.4600); [Polymath, arXiv 1407.4897](https://arxiv.org/abs/1407.4897); [Ford, On Bombieri's asymptotic sieve](https://ford126.web.illinois.edu/wwwpapers/asymsieve.pdf)
- Lean (planned): `column_miss`, `level_of_distribution`, `level_mono`, `bombieri_vinogradov`, `elliott_halberstam` (open hypothesis), `friedlander_granville`, `fixed_column_level`, `eh_bounded_gaps`, `geh_bounded_gaps`, `bombieri_asymptotic_sieve`
- Rests on: nothing (related: `ProgressionPNT`, `PrimeGapsBridge`, `ParityBarrier`, `MaierMatrix`)
- Status: Planned (cited, with one open hypothesis)

### 117. `SmoothLevel` — past the square root for cycles built from small wheels (cited)
With the widths restricted to cycles built from small wheels (divisors of the primorial modulus), the level is known past one half: Zhang one half plus 1/584, Polymath one half plus 7/300, Stadlmann one half plus 1/40 and then 0.5253; and any such level past one half gives bounded prime gaps (Motohashi-Pintz-Zhang). Cited; the proofs use Kloosterman sums and Deligne's bounds.
- Sources: [Zhang, Ann. of Math. 179 (2014)](https://doi.org/10.4007/annals.2014.179.3.7); [Polymath, arXiv 1402.0811](https://arxiv.org/abs/1402.0811); [Stadlmann, arXiv 2309.00425](https://arxiv.org/abs/2309.00425); [Li, arXiv 2505.09629](https://arxiv.org/abs/2505.09629) (records the 0.5253 value; find Stadlmann's own source before citing)
- Lean (planned): `zhang_smooth_level`, `polymath_smooth_level`, `stadlmann_smooth_level`, `smooth_level_bounded_gaps`
- Rests on: `LevelOfDistribution`, `DenseDivisibility` (related: `SmoothNumbers`, `PrimeGapsBridge`)
- Status: Planned (cited)

## Lonely Runner family: pile-ups, shifts and residue sieves (added 2026-11-23)

Nodes scoped in a discussion of whether the RNS helps with the Lonely Runner Conjecture, in the family "The Lonely Runner" on [`GRAPH.md`](../GRAPH.md) and the wheel. Most are proved in Lean; `LonelyRecords`, `LonelyConnections` and `JacobsthalTightness` are cited only, and are drawn as dashed nodes. The record proofs (8 to 15 runners) all run on a residue sieve over remainders of the speeds, which is RNS ground; none of them is formalized anywhere. Settled limit, recorded so it is not re-argued: a pile-up of the whole pack cannot free a locked runner, locked runners are the usual case, and the prime-power shift, the product grid and three-gap arguments do not break locks.

### 118. `PileUpLock` — the pile-up: when one runner can be freed while the rest are together
The pack is together at the start exactly at multiples of its combined cycle of lap times; the target is freed if and only if its lap time does not divide that cycle, and then sits at least a third of a lap away; a locked target is never separated by a pile-up. Shared-point form with the pack's speed differences. Original to this project (Geo's pile-up idea). Frees only some runners (about 25 percent of targets with three runners and speeds up to 30, about 1 percent with six runners and speeds up to 20, none of the consecutive-speed sets from four runners on).
- Sources: [formal-conjectures LonelyRunnerConjecture](https://google-deepmind.github.io/formal-conjectures/doc/FormalConjectures/Wikipedia/LonelyRunnerConjecture.html) (statement matched); [Rosenfeld, arXiv 2509.14111](https://arxiv.org/abs/2509.14111) (related Lemmas 4 and 5)
As proved, differs from the plan: times are fractions (equivalent to real times, a classical fact not proved here); the count of the target's spots is not stated, and the third-of-a-lap bound is part of `pile_up_frees_iff`. The family's shared words (`far`, `lonely_at`, `has_lonely_time`, and `lonely_runner_upto`, used only as a named hypothesis) are in `RNSNetwork/Vocabulary.lean`.
- Lean: `pack_together_iff`, `locked_never_separated`, `pile_up_frees_iff`; corollary in the proof file: `shared_point_pile_up`
- Rests on: nothing (related: `CRT`, `SmallDivisorPulse`, `TeamShift`)
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub Actions build, 2026-12-28).

### 119. `SmallDivisorPulse` — every small number divides a speed of any counterexample
If no speed is divisible by a number from 2 up to the field size, the time one over that number works; so the least common multiple of 2 up to the field size divides the product of a counterexample's speeds. Rosenfeld 2025, Lemma 4; the general form of the even/odd pulse.
- Sources: [Rosenfeld, The lonely runner conjecture holds for eight runners, Math. Comp. (2026), arXiv 2509.14111](https://arxiv.org/abs/2509.14111)
- Lean: `small_divisor_time_works`, `counterexample_lcm_dvd_product`
- Rests on: nothing (related: `PileUpLock`)
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub Actions build, 2026-11-23).

### 120. `TeamShift` — a team sharing a factor: shift the clock, the team stays put, the last runner moves
All moving runners but one share a factor: take a good time for the team and step by one over the shared factor; the team returns to place and the last runner reaches a good spot. Rosenfeld 2025, Lemma 5; the working form of the team idea. Conditional on the conjecture for one runner fewer (named hypothesis).
- Sources: [Rosenfeld, arXiv 2509.14111](https://arxiv.org/abs/2509.14111); [formal-conjectures LonelyRunnerConjecture](https://google-deepmind.github.io/formal-conjectures/doc/FormalConjectures/Wikipedia/LonelyRunnerConjecture.html)
As proved, differs from the plan: stronger than Rosenfeld's lemma, since the team's factor need only fail to divide the extra speed (the PileUpLock condition) rather than all speeds sharing no factor; the team must have at least two runners. `team_shift` is unconditional given the team's lonely moment; `team_shift_step` takes the conjecture for one runner fewer (`lonely_runner_upto`) as a named hypothesis.
- Lean: `team_shift`, `team_shift_step` (hypothesis `lonely_runner_upto`)
- Rests on: `ModulusLift` (related: `PileUpLock`)
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub Actions build, 2026-12-28). `team_shift_step` is conditional on the conjecture for one runner fewer.

### 121. `ResidueReduction` — only the remainders matter: a residue sieve for the lonely runner
At times that are fractions of the field size times a wheel, only the speeds' remainders matter; if every admissible list of remainders has a good time, every counterexample has a speed divisible by that wheel. Rosenfeld 2025, Lemma 6, with the Corollary 3 size bound (via Malikiosis-Santos-Schymura, as cited there) cited. The four- and five-runner checks are proved by a kernel pass (`small_field_checks`).
- Sources: [Rosenfeld, arXiv 2509.14111](https://arxiv.org/abs/2509.14111); [Rosenfeld, nine runners, arXiv 2512.01912](https://arxiv.org/abs/2512.01912)
As proved, differs from the plan: `residues_decide` is stated as `far_emod` (being far from the start depends only on the remainder); the residue check is stated over multisets of remainders, with Rosenfeld's sharing condition as "leaving out any one remainder, the rest share no factor with the modulus"; the speeds of the counterexample must share no common factor (Rosenfeld's normalization). Still planned: Rosenfeld's Corollary 3 size bound. Proved by a kernel pass over every increasing list of remainders (`decide +kernel`, split by the smallest remainder; about 70 seconds of build time): for four runners the residue check passes for the wheels 2, 3, 7, 11 and 13; for five runners it passes for 5 (`small_field_checks`, 2026-12-08). Checked numerically, not in Lean: for four runners it fails for 5.
- Lean: `far_emod`, `residue_check_forces_divisor`, `small_field_checks` (with `residue_check`)
- Rests on: `TeamShift`, `ModulusLift` (related: `SmallDivisorPulse`, `CRT`)
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub Actions build, 2026-12-29). `residue_check_forces_divisor` takes the conjecture for one runner fewer and the residue check as hypotheses. `small_field_checks` built 2026-12-08 (standard axioms).

### 122. `LonelyRecords` — the Lonely Runner Conjecture and its proved cases, up to fifteen runners (cited)
The conjecture (Wills 1967, Cusick 1973) as an open hypothesis in formal-conjectures' form; cited proved cases: up to seven (Barajas-Serra 2008; five by Cusick-Pomerance 1984), eight (Rosenfeld 2025), nine and ten (Trakulthongchai 2026; nine also Rosenfeld), eleven to thirteen (Sungkawichai-Trakulthongchai 2026), fourteen and fifteen (Allikvere 2026, unrefereed, computation not formally verified); Tao's finite-check reduction.
- Sources: [formal-conjectures LonelyRunnerConjecture](https://google-deepmind.github.io/formal-conjectures/doc/FormalConjectures/Wikipedia/LonelyRunnerConjecture.html); [Wikipedia](https://en.wikipedia.org/wiki/Lonely_runner_conjecture); [Barajas-Serra, arXiv 0710.4495](https://arxiv.org/abs/0710.4495); [Rosenfeld, arXiv 2509.14111](https://arxiv.org/abs/2509.14111); [Rosenfeld, arXiv 2512.01912](https://arxiv.org/abs/2512.01912); [Trakulthongchai, Electron. J. Combin. 33(2) P2.46, arXiv 2511.22427](https://arxiv.org/abs/2511.22427); [Sungkawichai-Trakulthongchai, arXiv 2604.23906](https://arxiv.org/abs/2604.23906); [Allikvere, arXiv 2609.02604](https://arxiv.org/abs/2609.02604); [Tao, arXiv 1701.02048](https://arxiv.org/abs/1701.02048)
- Lean (planned): `lonely_runner_conjecture` (open hypothesis), `lonely_up_to_seven`, `lonely_eight`, `lonely_nine_ten`, `lonely_eleven_to_thirteen`, `lonely_fourteen_fifteen`, `tao_finite_check`
- Rests on: nothing (related: `ResidueReduction`, `PileUpLock`)
- Status: Planned (cited, with one open hypothesis)

### 123. `ModulusLift` — a check passed at one cycle carries up to every multiple of it
A list of speeds good at a denominator is good at every multiple of it; being good depends only on the remainders; so lists whose remainders were good at a smaller cycle never need checking at a larger cycle built on it, and a shared factor with the smaller cycle carries up. Trakulthongchai 2026, Definition 6 and Lemma 7: the modulus sieve behind nine and ten runners. The same climb as rotating one more wheel into the combined cycle.
- Sources: [Trakulthongchai, Nine and ten lonely runners, Electron. J. Combin. 33(2) P2.46, arXiv 2511.22427](https://arxiv.org/abs/2511.22427)
- Lean: `far_scale`, `good_lifts`, `good_residues`, `good_at_map_emod_of_dvd`, `gcd_ne_one_of_dvd` (with `good_at`)
- Rests on: nothing (related: `ResidueReduction`, `CRT`)
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub Actions build, 2026-11-23).

### 124. `FieldSizeTimes` — times with the number of runners as denominator
With the number of runners as denominator, one part of the lap is exactly the loneliness distance, so a runner is far enough exactly when it is not at the start, and the runner standing still is lonely exactly when no speed times the numerator is a multiple of the number of runners. The consecutive speeds are lonely at such a time exactly when the numerator shares no factor with the number of runners; for a prime number of runners, exactly when the numerator is not a multiple of it. The easy half of Sungkawichai and Trakulthongchai's Remark 3.2. Not proved: that these are the only lonely times of the consecutive speeds, and their polynomial method (Proposition 4.1).
- Sources: [Sungkawichai and Trakulthongchai, arXiv 2604.23906](https://arxiv.org/abs/2604.23906); [Goddyn and Wong, Tight instances of the lonely runner, Integers 6 (2006) A38](https://www.sfu.ca/~goddyn/Papers/063tight_lonely_runner.tex.txt)
- Lean: `field_size_far_iff`, `field_size_lonely_iff`, `consecutive_field`; corollary in the proof file: `consecutive_prime_field`; still planned: Proposition 4.1
- Rests on: nothing (related: `SmallDivisorPulse`, `JacobsthalTightness`)
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub Actions build, 2026-12-28).

### 125. `LonelyConnections` — the Lonely Runner under other names (cited)
Equivalent forms: Wills' Diophantine approximation (with Kronecker's reduction from real to whole-number speeds), Cusick's view-obstruction problem and billiard trajectories, the covering radius of lattice zonotopes (Henze-Malikiosis), the Lonely Runner polyhedra (Beck-Hoşten-Schymura). One-way: the conjecture implies a nowhere-zero flow statement (Bienia et al.) and colouring bounds for distance graphs; coprime mappings give the conjecture for small speeds. The shifted version is false from five moving runners (Blanco-Criado-Santos 2026).
- Sources: [Perarnau and Serra, survey, arXiv 2409.20160](https://arxiv.org/abs/2409.20160); [Cusick 1973](https://doi.org/10.1007/BF01832623); [Henze and Malikiosis, arXiv 1609.01939](https://arxiv.org/abs/1609.01939); [Beck, Hoşten and Schymura, arXiv 1606.01783](https://arxiv.org/abs/1606.01783); [Bienia et al. 1998](https://doi.org/10.1006/jctb.1997.1770); [Blanco, Criado and Santos, arXiv 2603.24784](https://arxiv.org/abs/2603.24784)
- Lean (planned): `kronecker_real_to_integer`, `view_obstruction_equiv`, `zonotope_covering_equiv`, `lr_implies_flows`, `lr_implies_distance_graphs`, `coprime_mappings_small_speeds`, `shifted_lr_false`
- Rests on: nothing (related: `LonelyRecords`, `JacobsthalTightness`)
- Status: Planned (cited)

### 126. `JacobsthalTightness` — tight lonely runners wait on Jacobsthal's problem (cited)
Tight speed sets (best loneliness exactly one over the number of runners) can be built by speeding up consecutive runners when every number in a stretch shares a factor with a given number: Jacobsthal's problem, the longest run of blocked positions in one wheel cycle. Erdős' long blocked runs give tight sets; Pomerance showed a range of speeds gives no tight set; the survey says closing the gap, and Tao's question about speeds up to twice the field size, need better Jacobsthal bounds. Links the Lonely Runner family to `BlockingRuns`, `LargestGap`, `KanoldBound` and `JacobsthalQuadratic`.
- Sources: [Perarnau and Serra, survey, Sections 4 and 8.2, arXiv 2409.20160](https://arxiv.org/abs/2409.20160); [Goddyn and Wong 2006](https://www.sfu.ca/~goddyn/Papers/063tight_lonely_runner.tex.txt); [arXiv 2608.13599](https://arxiv.org/abs/2608.13599)
- Lean (planned): `pomerance_not_tight`, `bohman_peng_small_speeds`; the one- and several-runner constructions are proved in `TightFromBlockedRun` (127)
- Rests on: nothing (related: `BlockingRuns`, `LargestGap`, `KanoldBound`, `JacobsthalQuadratic`, `FieldSizeTimes`)
- Status: Planned (cited); the tight-set constructions are proved in `TightFromBlockedRun`

### 127. `TightFromBlockedRun` — a run of blocked numbers makes a tight lonely runner
The consecutive speeds are tight (Dirichlet's pigeonhole: every fractional time has one of them within one part of the start). Speed up the runner of speed r to m times its speed: if every number from (number of runners − r) up to m times that, minus one, shares a factor with r — a run of positions blocked by the wheels of r — the set stays tight. Proof by Goddyn and Wong's one-step replacement: at a time when only the sped-up runner could have been close, either a smaller wheel of r is close instead, or an unchanged runner whose speed is the inverse remainder for r is, and the blocked run keeps that runner unchanged. A blocked run is shorter than the speed blocking it, which keeps the sped-up runner off the fence post at one over the number of runners. As proved, differs from the source: times are fractions ("never strictly lonely" means every fractional time has a runner within one part); only the sufficiency direction. Several runners (Theorem 3.1; one runner is the special case): speed them up one at a time; every sped-up speed is even (its blocked run holds a power of 2) and more than half the field, so the replacement never needs a runner already sped up, and the sped-up speeds never collide. Goddyn and Wong's Bertrand-postulate run bound is not needed. Not proved: the necessity direction, real times.
- Sources: [Goddyn and Wong, Tight instances of the lonely runner, Integers 6 (2006) A38](https://www.sfu.ca/~goddyn/Papers/063tight_lonely_runner.tex.txt) (Theorems 2.1 and 3.1, Lemma 3.2); [arXiv 2608.13599](https://arxiv.org/abs/2608.13599) (Theorem 1.1)
- Lean: `consecutive_covered`, `one_step_replacement`, `blocked_run_short`, `accelerated_large`, `accelerated_even`, `several_acceleration_tight` (with `near`, `never_strictly_lonely`, `blocked_run`, `multi_accelerated`); corollary in the proof file: `single_acceleration_tight`
- Rests on: `FieldSizeTimes` (related: `JacobsthalTightness`, `BlockingRuns`)
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub Actions build, 2026-12-29).


### 128. `GoldbachStacks` — Goldbach's conjecture as a building problem with prime stacks
Original to this project (Geo's stack picture). Each odd prime is a stack two wide with one point sticking up: 3 is height 1, 5 height 2, 7 height 3, 11 height 5. Two stacks put together make twice their total height plus 2, so Goldbach's conjecture becomes: building every pair of stacks never leaves a target height from 2 on unbuilt. Proved: the usual form (every even number above 2 is a sum of two primes) is the same as the odd-prime form (every even number from 6 on is a sum of two odd primes); the stacks never leave a gap exactly when the odd-prime form holds; and the frontier form (as stacks arrive in order, every target up to a new stack's height is already built from the stacks before it) is the same as no gap, hence the same as Goldbach's conjecture. Equivalences only; the conjecture itself stays open. Added the same day: at the wheel of size 3 every stack above height 1 has height leaving remainder 0 or 2, never 1; and at any single wheel (any prime), the heights whose stacks survive it reach every remainder in pairs, so no one wheel forces a gap (the wheel removes one height class; two bad classes for a pair, at least three classes from the wheel of size 3 on; the wheel of size 2 removes nothing). Resting on `CRT` (added the same day): for the combined cycle of all the wheels below any bound, every target position is the sum of two positions whose stacks survive every wheel of the cycle; the pairs chosen wheel by wheel are joined through the Chinese Remainder Theorem. This is the stack form, without counting, of the positivity of Hardy and Littlewood's Goldbach constant. The open part, stated exactly (added the same day): the window statement `window_no_gap`, never claimed, says every target from 2 on is two heights from 1 up to one less than the target whose stacks survive every wheel up to the square root of twice the target plus 1. That range is far shorter than the combined cycle of those wheels, so the combined-cycle result does not reach it. Proved: the window statement holds exactly when the stacks never leave a gap, and exactly when Goldbach's conjecture holds. Not proved: the window statement. Added 2026-12-04, the layer picture (Geo's): when a stack arrives it is put together with every stack no taller than itself, and those targets form its layer, which is the whole stack pattern so far slid over by the new height. Proved: a layer runs from one above its height to twice it; every target lies in the span of some stack's layer (Bertrand's postulate, from Mathlib); a layer slid over by the difference in height lies inside every later layer; and for two stacks in a row the later layer is exactly the earlier one slid over plus one new mark at twice the new height. The layer cover `layers_cover`, never claimed, is proved equivalent to no gap and to Goldbach's conjecture. Added 2026-12-06, three exact facts from the layer notes (docs/GOLDBACH_NOTES.md): the rail rule (two primes from 5 on that add to twice a stack count are both on the 6n+1 rail for remainder 1 on division by 3, both on the 6n-1 rail for remainder 2, one on each for remainder 0) with the matching distance rule, both resting on Wheel6; the reach of a fill is the prime gaps added up over the shifts; and a wheel's two combs for an even number coincide exactly when the wheel divides it and share no split point otherwise. Not proved: the layer cover.
- Sources: [Goldbach's conjecture](https://en.wikipedia.org/wiki/Goldbach%27s_conjecture); [Hardy and Littlewood, Partitio Numerorum III (1923)](https://doi.org/10.1007/BF02403921); [Bertrand's postulate](https://en.wikipedia.org/wiki/Bertrand%27s_postulate); [OEIS A082467](https://oeis.org/A082467)
- Lean: `goldbach_iff_odd_goldbach`, `no_gap_iff_odd_goldbach`, `frontier_ahead_iff_no_gap`, `frontier_ahead_iff_goldbach`, `stack_mod_three`, `wheel_no_gap`, `wheels_no_gap`, `window_no_gap_iff_no_gap`, `window_no_gap_iff_goldbach`, `layer_span`, `window_has_stack`, `layer_shift`, `layer_next`, `layers_cover_iff_no_gap`, `layers_cover_iff_goldbach`, `rail_rule`, `distance_rule`, `reach_is_gap_sum`, `combs_coincide_iff`, `combs_apart` (with `window_no_gap` and `layers_cover` (open, stated only), `layer`, `is_stack`, `built`, `goldbach`, `odd_goldbach`, `no_gap`, `frontier_ahead`)
- Rests on: `CRT` (`wheels_no_gap` only; related: `Schnirelmann`, `SelbergTwinRails`)
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub Actions build, 2026-11-23; layers 2026-12-04; rails, reach and combs 2026-12-06).


### 129. `CollatzHub` — the Collatz map seen from the 6n-2 hub
Original to this project (Geo's hub picture). Every odd step of the Collatz 3x+1 map lands on a number 6n-2, the hub. From the hub the map takes one of three loops back to the hub, chosen by the index n: the bad loop through the 6n-1 column when n is even (the index grows by half), the loop through 6n+2 and 6n+1 when n leaves remainder 1 on division by 4 (about three quarters), and the loop through 6n+2 straight back when it leaves remainder 3 (about a quarter). Proved: the three loops are the Collatz map; a run of bad loops from 2^k·m ends at 3^k·m; exit pairing (the runs from 2^(k+1)·m and 2^k·m meet one loop after they end whenever 3^k·m leaves remainder 1 on division by 4); the ladder 4v-1, the run entry 2v/3 and the branch entry (4v-1)/3 are the only ways into a value; the ladder is times 4 in hub values and cycles through the remainders on division by 3; the exit pair is built into the ladder; only the bad loop raises the index, so every peak ends a run; every climb to a peak divisible by 3 passes through two thirds of it; and four consecutive indices from a multiple of 4 step to four indices adding up to exactly one less (the exact fair-game average). Added the same day, the counting formula for mountains: for a value below a ceiling and not on a cycle, its tree below the ceiling (every index reaching it without reaching the ceiling) has the value itself plus the trees of its ladder rung, its run entry (when divisible by 3) and its branch entry (when leaving remainder 1 on division by 3); at or above the ceiling the tree is empty. Unrolled up the ladder it gives the ladder sum, also proved: a mountain's size is the sum over its ladder rungs below the ceiling of each rung plus its run entry's or branch entry's tree, and rung i has hub value 4^i times the starting hub value. Also proved: the smaller peaks inside a mountain (members where a run ends) are exactly its members leaving remainder 3 on division by 6; measured, they are about 2 in 9 of its members. Also proved: a peak leaving remainder 5 on division by 16 is beaten three loops later and one leaving remainder 13 two loops later, so neither is ever a final peak (measured: these two endings are 59% of the records a climb later beats and none of its final peaks). Also proved (from 2026-11-28, added 2026-12-06): after a climb's first step, the nearest ladder number into each climb point (4v + 1) is a multiple of 3, so a smaller number can only join a climb point through 16v + 5 or a later ladder number (`climb_ladder_dead`, notes section 53). Not proved: the Collatz conjecture, stated in hub form as `collatz_hub_form`.
- Sources: [Collatz conjecture](https://en.wikipedia.org/wiki/Collatz_conjecture); [Lagarias, The 3x+1 problem: an overview (2021)](https://arxiv.org/abs/2111.02635); [Lagarias and Weiss (1992)](https://doi.org/10.1214/aoap/1177005779)
- Notes: [`COLLATZ_NOTES.md`](COLLATZ_NOTES.md) records the whole session (the diagram and its corrected labels, the exit table, the linking sieve, ladder chunks, climbers, shared peaks, funnels and mountains, critical branching, the dip law, the fair game, the rising tide, the Lyapunov search, smaller peaks, pioneers and their staircase, runaways, coverage of escape routes, the floor on backward trees, digit signatures of climbers, the staircase's free steps), each item marked proved, measured or heuristic; the scripts that reproduce the measurements are in [`scripts/collatz/`](../scripts/collatz/README.md)
- Lean: `hub_step_tracks_collatz`, `run_formula`, `exit_pairing`, `predecessors_complete`, `ladder_entry`, `ladder_cycle`, `run_entry`, `pairing_is_ladder`, `up_only_on_bad_loop`, `funnel_trunk`, `fair_block`, `counting_step`, `count_zero_at_ceiling`, `rung_hub_value`, `ladder_sum`, `sub_peak_rule`, `free_step`, `block_handoff`, `block_chain`, `block_of_ones_drops`, `climb_formula`, `halving_formula`, `one_drop_tide`, `block_step`, `block_landing`, `block_ending_lift`, `two_blocks`, `shape_landing`, `cycle_equation`, `cycle_shape_tests`, `neg17_handoff`, `neg17_chain`, `digit_carry`, `base3_law`, `peak_signature`, `short_descents`, `climbs_never_merge`, `drop_onto`, `shadow_length`, `base6_steps`, `hub_base6`, `n_register`, `syr_carry`, `ending_decides`, `fork_rules`, `syr_landing`, `offset_third`, `terras_certificate`, `terras_needs_long_trip` (conditional on `PowerGap`) (with `collatz_hub_form` (open, stated only), `col`, `hubStep`, `hubIter`, `reachesBelow`, `ancBelow`, `rung`, `rungCount`, `parityWord`, `oddCount`, `halvingCount`, `shapeOffset`, `syr`, `tOdd`, `syrOffset`)
- Rests on: nothing (related: `Wheel6`)
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub Actions build, 2026-11-24).

### 130. `TerrasStoppingTime` — Terras's coefficient stopping time
Terras (1976), the first major paper on the Collatz map, read with CollatzHub's one-digit step (halve an even number, send an odd number x to (3x+1)/2). The coefficient stopping time of a number is the first step where the growth factor, 3 to the number of odd steps over 2 to the number of steps, falls below 1. Stated here: every pattern of odd and even steps of a given length is taken by some ending below the matching power of 2 (the existence half of Terras's Theorem 1.2); a step count is a coefficient stopping time exactly when it is 1 or the largest power of 3 not above 2^k is above 2^(k-1), so the counts 3, 6, 9, 11, 14, 17, ... never occur (Theorem 2.1 and Corollary 2.5, matching Terras's Table B); the coefficient stopping time is fixed on each residue class modulo 2^k (Proposition 1.6); and it never comes after the stopping time (Proposition 1.8). Also the finite-block law for paradoxical sequences (Rozier and Terracol's term): along a residue class modulo 2^j, a pattern whose growth factor is below 1 comes back up to its start only on an initial block of the class, set by the gap 2^j - 3^(odd steps), so each pattern has finitely many. Not proved: Terras's Conjecture 2.9, that the two stopping times agree from 2 on, stated as `terras_coefficient_conjecture`.
- Sources: [Terras (1976)](https://eudml.org/doc/205476); [Rozier and Terracol (2026)](https://arxiv.org/abs/2502.00948); earlier Lean work on Theorem 1.2: [Collatz-Map-Basics](https://github.com/rwst/Collatz-Map-Basics)
- Lean: `shape_realized`, `terras_values`, `coeff_stop_coset`, `coeff_stop_le_stop`, `paradox_block` (with `terras_coefficient_conjecture` (open, stated only), `IsCoeffStop`, `IsStop`, `TerrasTest`)
- Rests on: `CollatzHub` (`ending_decides`, `fork_rules`, `syr_landing`, `syr_carry`)
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub Actions build, 2026-11-29). The conjecture is stated only.

### 131. `SmallCycles` — no small positive Collatz cycles
Stérin and Woods's Open Problem 3.2: no number returns to itself after m one-digit Collatz steps with 0 < m at most the ceiling of log2 of the number. Proved, with the ceiling read literally, from the cycle equation (`syr_landing`), the offset bound (the +1s count most when the odd steps come last), a finite check (only 8 steps with 5 odd survives, whose one candidate 129 is not a cycle), and Ellison's 1971 lower bound on |2^x − 3^y|, taken as the named hypothesis `EllisonWeak` (weakened to whole numbers: 10^x · (2^x − 3^y) > 18^x). The statement also follows from Belaga's 2003 bound on the largest element of a cycle; this is an explicit, elementary proof of it. Notes section 50 has the paper proof and the independent reviewer's checks.
- Sources: [Stérin and Woods](https://arxiv.org/abs/2007.06979); Belaga (2003), Acta Arith. 106, as summarized in [Lagarias's annotated bibliography](https://arxiv.org/abs/math/0608208); [Ellison (1971)](http://www.numdam.org/item/STNB_1970-1971____A10_0/); [Waldschmidt](https://arxiv.org/abs/0908.4031)
- Lean: `no_small_cycles` (conditional on `EllisonWeak`)
- Rests on: `CollatzHub` (`syr_landing`)
- Status: Clean, conditional on `EllisonWeak` (an outside result, Ellison 1971). Proved; `#print axioms` shows only the standard three (GitHub Actions build, 2026-11-30).

### 132. `CollatzLaws` — exact laws from the Collatz notes
Exact results from COLLATZ_NOTES sections 42, 44 and 49, with CollatzHub's one-digit step. The same-quotient law: after any number of steps, the number reached divided by 3 to the number of odd steps, rounded down, equals the start divided by 2 to the number of steps, rounded down (so the start is below 2^k exactly when the number reached is below 3^(odd steps)). Pioneer climbs never share a value: two pioneers whose climbs to their peaks meet are the same number. Powers of 3 repeat modulo powers of 2, so the steps after the top of a run are periodic in the run length. The mirror law (added 2026-12-27): for even e, 2^e + 2 ends in exactly one more base-3 zero than e − 1 does (Lemma 1 of KokunoYumeto's all-even note, where it places each family of shared-future pairs on its base-3 layer).
- Sources: [Collatz notes](COLLATZ_NOTES.md), sections 42, 44, 49; [KokunoYumeto, collatz-workbench, all-even note](https://github.com/KokunoYumeto/collatz-workbench/blob/main/collatz_reconstruction/research_program/all_even_join_extension_20260916/note.md), Lemma 1
- Lean: `same_quotient`, `pioneer_peaks`, `three_pow_period`, `run_periodic` (with `IsPeak`, `IsPioneer`); `ternary_zeros_two_pow` (added 2026-12-27)
- Rests on: `CollatzHub` (`syr_carry`, `ending_decides`)
- Status: Done. Built on GitHub, standard axioms only (2026-11-30; `ternary_zeros_two_pow` 2026-12-27).

### 133. `BrocardPhases` — what the square start fixes, and the exact error term
A slot is the base prime's square plus an offset. A wheel hits a slot exactly when it divides its distance below the base prime, squared, plus the offset. A wheel that hits a slot makes minus the offset a square on that wheel (Legendre symbol 1), so a wheel leaving 3 on division by 4 never hits a slot whose offset is a square unless it divides the base prime and the root. The slot is on the 6n±1 tracks exactly when the offset leaves 0 or 4 on division by 6, and it leaves the offset plus one on division by 24. Two wheels sharing a slot, the smaller being its smallest prime factor, have the smaller squared times the larger below the window's top. The Step C identity: the primes in the window number exactly the main term (window length less one, times the product of one minus each reciprocal of the primes up to the base prime) minus the phase error (a signed sum, over every set of those primes, of the remainders of the window's two ends on the set's product, over that product); so Brocard at one base prime is exactly "phase error at most main term minus 4". Large-gap windows: given the Riemann hypothesis (`AlpogeRH`) and the cited Carneiro–Milinovich–Soundararajan bound (`PrimeGapCMS`), every window longer than four times (22/25 × next prime × log of its square) plus 4 holds four primes; that is 6 of the 1,228 windows below 10,000 and about 1.3 percent of windows below a million. On the 6n±1 tracks: the window has (next square − base square)/6 slots on the 6n−1 track and one fewer on the 6n+1 track (2 and 3 cause no rounding); its primes are its 6n+1 primes plus its 6n−1 primes; and each track's primes are exactly its slots times the product over the wheels from 5 to the base prime of one minus the reciprocal, minus the track error (one term per set of wheels from 5 up: the slots over the set's product less the slots the product covers), so Brocard at one base prime is "the two track errors together at most the two main terms together minus 4". Nothing bounds the phase error; numerically it runs about 11 percent of the main term (Mertens' constant), never small (see `BROCARD_NOTES.md`).
- Sources: [Legendre sieve](https://en.wikipedia.org/wiki/Legendre_sieve); [Legendre symbol](https://en.wikipedia.org/wiki/Legendre_symbol); [sums of two squares](https://en.wikipedia.org/wiki/Fermat%27s_theorem_on_sums_of_two_squares); [Mertens' theorems](https://en.wikipedia.org/wiki/Mertens%27_theorems); [Brocard's conjecture](https://en.wikipedia.org/wiki/Brocard%27s_conjecture)
- Lean: `hit_rule`, `residue_condition`, `residue_legendre`, `two_square_slots`, `collision_floor` (`RNSSolutions/BrocardPhases.lean`); `empty_set_hits`, `window_two_columns`; `slot_classes`, `slot_mod_24`, `step_c_identity`, `brocard_at_iff`, `column_slot_count`, `column_step_c`, `brocard_at_iff_columns` (steps, assembled); `large_gap_windows` (step, conditional on `PrimeGapCMS.cms_prime_gap` and `AlpogeRH.riemann_hypothesis`)
- Rests on: `UnitSquares24` (`prime_sq_mod_24`), `Sawtooth` (`legendre_count`, `column_legendre_count`), `PrimeGapCMS` (`cms_prime_gap`), `AlpogeRH` (`riemann_hypothesis`) (related: `BrocardWindow`, `BrocardPrediction`, `BrocardWindowLength`, `GapConjectures`, `QuadraticCharSum`, `ParityBarrier`)
- Status: Done. Built on GitHub, standard axioms only (2026-12-02).

### 134. `AlpogeRH` — the Riemann hypothesis (outside source)
Every nontrivial zero of the Riemann zeta function has real part one half (Mathlib's `RiemannHypothesis`). Levent Alpöge released a Lean proof on 2026-11-20 (about 17 million lines, depending only on Mathlib, found working with Claude); the Lean FRO and the Mathlib Initiative certified the statement and the proof on 2026-11-21. Not rebuilt here, so it enters other nodes as a named hypothesis.
- Sources: [Scientific American](https://www.scientificamerican.com/article/the-ai-riemann-hypothesis-proof-is-almost-certainly-true-independent-mathematicians-attest/); [Nature](https://www.nature.com/articles/d41586-026-03835-0)
- Lean: `riemann_hypothesis` (outside proof)
- Rests on: nothing (related: `VonKochBound`, `PrimeGapCMS`)
- Status: Outside source; proof not rebuilt in this repository.

### 135. `PrimeGapCMS` — a prime within 22/25 of the square root times the log (cited)
Carneiro, Milinovich and Soundararajan (2019): if the Riemann hypothesis holds, every x from 4 on has a prime between x and x + (22/25)·√x·log x. Cited, not reproduced in Lean; the step from the Riemann hypothesis to this bound is Fourier analysis on the zeta zeros and is not formalized here.
- Sources: [Fourier optimization and prime gaps](https://doi.org/10.4171/CMH/467) ([arXiv](https://arxiv.org/abs/1708.04122)), Theorem 5
- Lean: `cms_prime_gap` (cited)
- Rests on: nothing in Lean (related: `AlpogeRH`, `VonKochBound`, `BrocardPhases`)
- Status: Cited.

### 136. `TraversalOrder` — the order one rotating wheel visits the survivors
With every wheel frozen but one, the surviving positions are evenly spaced, one step apart, the step being the product of the frozen wheels (the set `UniformSubdivision` counts). Numbering survivors by size, rung j at base plus j times step: the rotating wheel's reading advances by a fixed step-mod-the-wheel each rung up, and the rungs themselves rise by a fixed step in size, so one fixed backward rotation walks the survivors from largest to smallest. When the step shares no factor with the wheel (it is a product of other wheels, so it never does), one full turn lands on every reading exactly once — a single closed cycle (the star polygon on the wheel with the stride as its step); the inverse of the stride is the number of rungs it takes to move the reading forward one notch. The visiting-order sawtooth, distinct from the `Sawtooth` node (Legendre's survivor-count-minus-share). Original to this network; the three-gap structure of the run lengths is noted as motivation only.
- Sources: [Three-gap theorem](https://en.wikipedia.org/wiki/Three-gap_theorem) (motivation for the run lengths, not formalized)
- Lean: `traversal_stride`, `traversal_monotone`, `traversal_covers`, `traversal_winding` (`RNSSolutions/TraversalOrder.lean`)
- Rests on: nothing (related: `UniformSubdivision`, `Sawtooth`, `WheelOrder`)
- Status: Done. Built on GitHub, standard axioms only (2026-12-08).

### 137. `TwinLift` — every viable twin position survives the next wheel
Freeze any set of wheels and take a position on their combined cycle where a twin pair is not blocked. Adding the next wheel q (a prime from 5 up, not dividing the cycle length) splits that position into q copies, one per turn of the frozen cycle; exactly two copies are blocked on the new wheel (one for each number of the pair) and exactly q − 2 stay viable. Since q − 2 is at least 3, no viable twin position ever dies out: patterns nest inside patterns forever. Local half only: it does not show a viable position lands on a number whose larger wheels are clear, so it does not by itself give infinitely many twin primes.
- Sources: [Chinese remainder theorem](https://en.wikipedia.org/wiki/Chinese_remainder_theorem); the twin factor p − 2 is classical (Brun 1919; Hardy and Littlewood 1923). The single-position lift is stated here.
- Lean: `twin_lift_two_blocked`, `twin_lift_count` (`RNSSolutions/TwinLift.lean`)
- Rests on: nothing (related: `SurvivorCount`, `TraversalOrder`, `Admissibility`, `HardyLittlewood`)
### 138. `TwinIndexForms` — the twin index and the forms 6xy ± x ± y
Writing numbers on a cycle as a turn count and a balanced remainder, a product carries in its turn count: (x a + a₁)(x b + b₁) = x(x a b + a b₁ + b a₁) + a₁b₁. With the cycle of 6 and remainders ±1, the index m of the pair 6m − 1, 6m + 1 is a twin index exactly when m is of none of the forms 6xy + x + y, 6xy − x − y, 6xy + x − y (x, y ≥ 1), and the twin prime conjecture is equivalent to infinitely many indices avoiding all three. The characterization is Jon Perry's (OEIS A002822, 2002), rediscovered by F. Balestrieri (2011, Theorem 1.1). The balanced-remainder rule is a standard identity, found independently by Geoffrey Fischer; reading it as the index doing the carrying is this network's. The equivalence restates the conjecture; it does not prove it.
- Sources: [OEIS A002822](https://oeis.org/A002822) (Jon Perry); [Balestrieri, arXiv:1106.6050](https://arxiv.org/abs/1106.6050); [OEIS A067611](https://oeis.org/A067611)
- Lean: `balanced_product`, `twin_index_iff`, `twin_conjecture_iff` (`RNSSolutions/TwinIndexForms.lean`); open statements `twin_prime_conjecture`, `infinitely_many_free_indices`
- Rests on: nothing (related: `ColumnStructure`, `TwinLift`, `HardyLittlewood`)
### 139. `FermatMersenneWheels` — Fermat and Mersenne numbers on the wheels
Where the Fermat numbers 2^(2^j) + 1 and the Mersenne numbers 2^p − 1 sit in the 6n±1 framework, and which wheels can block them. From j = 1 on every Fermat number is at 6n − 1 and its index n steps to 6n² − 4n + 1 at the next one; for odd exponents every Mersenne number is at 6n + 1 and raising the exponent by 2 steps n to 4n + 1. Each wheel gets one chance: it blocks at most one Fermat number (Goldbach) and at most one Mersenne number with a prime exponent. A wheel blocking the j-th Fermat number (j ≥ 2) is k·2^(j+2) + 1 (Euler, sharpened by Lucas); a wheel blocking 2^p − 1 leaves 1 on division by 2p (Fermat); and when p leaves 3 on division by 4 and 2p + 1 is prime, wheel 2p + 1 always blocks 2^p − 1 (Euler 1750, Lagrange 1775). The wheel facts are classical; the columns, index steps and the wheel reading are this network's. Nothing here decides how many Fermat or Mersenne primes there are.
- Sources: [Fermat number](https://en.wikipedia.org/wiki/Fermat_number); [Mathlib Fermat.lean](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/NumberTheory/Fermat.lean); [Mersenne divisor form](https://proofwiki.org/wiki/Factor_of_Mersenne_Number_Mp_is_of_form_2kp_%2B_1); [Euler and Lagrange on Mersenne divisors](https://t5k.org/notes/proofs/MerDiv2.html)
- Lean: `fermat_column`, `fermat_index_step`, `mersenne_column`, `mersenne_index_step`, `fermat_one_wheel`, `mersenne_one_wheel`, `fermat_wheel_form`, `mersenne_wheel_form`, `euler_lagrange_block` (`RNSSolutions/FermatMersenneWheels.lean`)
- Rests on: nothing (related: `ColumnStructure`, `SophieGermainWheel`, `Infinitude`)
- Status: Done. Built on GitHub, standard axioms only (2026-12-09).
### 140. `LottPonagandla` — polynomial progressions in the generalized twin primes (cited)
Lott and Ponagandla (2025), Corollary 1.2: there is one gap b ≤ 246 such that, for every finite list of integer polynomials vanishing at 0, some x, y make every x + P(y) and every x + P(y) + b prime; the gap is chosen before the polynomials. Their proof freezes the small wheels (the W-trick): it starts on a position of the small wheels' cycle that blocks neither n nor n + b and steps by multiples of that cycle, so the frozen wheels stay put; the larger wheels are handled by averaging (Maynard's sieve weights and transference), not wheel by wheel. Cited, not proved in Lean.
- Sources: [Lott and Ponagandla, arXiv:2505.17375](https://arxiv.org/abs/2505.17375), Corollary 1.2; [Lott, Magyar, Petridis, Pintz, arXiv:2504.14424](https://arxiv.org/abs/2504.14424) (transference)
- Lean: `lott_ponagandla_statement` (cited)
- Rests on: nothing in Lean (related: `TwinLift`, `PolynomialPatterns`, `LevelOfDistribution`)
- Status: Cited.

### 141. `TwinSquareWindow` — twin primes as open pairs below the next prime's square
Freeze the wheels up to a prime p and let q be the next prime. Between p and q² the frozen wheels are every wheel a number carries, so a number there that no frozen wheel blocks is prime. Hence the twin prime conjecture says exactly that, for infinitely many p, some pair n, n + 2 lies between p and q² with both numbers open on every wheel up to p; each twin pair picks its own p, the largest prime whose square is at most the pair's top. An elementary consequence of the square-root test (the sieve of Eratosthenes); no published source for the equivalence in this form was found. The wheel wording was introduced by Claude in a discussion with Geoffrey Fischer on 2026-12-09. It restates the conjecture; it does not prove it.
- Sources: [Sieve of Eratosthenes](https://en.wikipedia.org/wiki/Sieve_of_Eratosthenes); [Bertrand's postulate](https://en.wikipedia.org/wiki/Bertrand%27s_postulate) (used in the proof)
- Lean: `open_below_next_square`, `twin_window_iff` (steps, assembled); open statement `twin_prime_conjecture`
- Rests on: `SquareRootShield` (`square_root_shield`) (related: `BirdseySchay`, `TwinLift`, `TwinIndexForms`, `HardyLittlewood`)
- Status: Done. Built on GitHub, standard axioms only (2026-12-10).

### 142. `RationalPyramid` — rooms, pairs, the pyramid of fractions, and the trails to the reals
Sizes of infinity by filling rooms with none left over. The reals from any point of the number line to any other, keeping the first end and leaving out the second, pair off two to a room as mirror images across the middle (the kept end and the middle share the last room). Measured from 0 in either direction, no room belongs to two starts; between any two points a mirror pair still tells where the middle is. In the pyramid of all fractions every spot is one start (the fraction in lowest terms) and one multiple; the repeats of each start never end, though their set of values has one member. The pyramid fits on one path and the reals do not; still, each positive irrational has its own endless trail of fractions in the Stern-Brocot tree, which closes in on it. The mathematics is classical (Cantor; Stern; Brocot); the arrangement, reading pairs and spots by their starts, the room shared by the kept end and the middle, and pairing at any point of the number line are Geoffrey Fischer's. It stands alone: it uses no wheels, and nothing here is a statement about primes.
- Sources: [Cantor's diagonal argument](https://en.wikipedia.org/wiki/Cantor%27s_diagonal_argument); [Stern-Brocot tree](https://en.wikipedia.org/wiki/Stern%E2%80%93Brocot_tree); [Rational number](https://en.wikipedia.org/wiki/Rational_number); [Hilbert's hotel](https://en.wikipedia.org/wiki/Hilbert%27s_paradox_of_the_Grand_Hotel)
- Lean: `pairs_fill`, `room_has_one_start`, `pair_has_one_middle`, `start_and_multiple`, `endless_skips`, `pyramid_listed`, `trail_closes_in`, `trail_is_unique` (`RNSSolutions/RationalPyramid.lean`)
- Rests on: nothing; stands alone
- Status: Done. Built on GitHub, standard axioms only (2026-12-26).

### 143. `AdmissibleTuplesTauCeti` — admissible patterns and the W-trick (Tau Ceti)
Tau Ceti, the AI-written Lean library of the Tau Ceti project, proves the basic facts about offset patterns that `Admissibility` also proves, in residue-class language: a pattern needs checking only on the wheels no larger than its number of offsets, and a pattern whose shifts are all prime infinitely often must be admissible. It states the prime k-tuples conjecture as a named statement and proves it gives infinitely many twin primes, proves the W-trick (an admissible pattern has a starting point below any cycle at which every offset is open on the whole cycle), and proves that a number survives every wheel up to m exactly when it shares no factor with the primorial of m. Definitions and statements copied word for word as named hypotheses.
- Sources: [Tau Ceti Admissible/Tuples.lean](https://github.com/TauCetiProject/TauCeti/blob/main-2026-12-25/TauCeti/NumberTheory/Admissible/Tuples.lean); [Admissible/WTrick.lean](https://github.com/TauCetiProject/TauCeti/blob/main-2026-12-25/TauCeti/NumberTheory/Admissible/WTrick.lean); [Primorial.lean](https://github.com/TauCetiProject/TauCeti/blob/main-2026-12-25/TauCeti/NumberTheory/Primorial.lean); [Maynard 2015](https://doi.org/10.4007/annals.2015.181.1.7)
- Lean (outside claims): `admissible_iff_card_image_mod_lt`, `admissible_of_infinite_prime_translates`, `prime_tuples_infinite_twins`, `admissible_exists_coprime_shift`, `coprime_primorial_iff` (with `IsAdmissible`, `primeTranslates`); open statement `PrimeTuplesConjecture`; word for word from Tau Ceti at tag main-2026-12-25
- Rests on: Mathlib only (related: `Admissibility`, `HardyLittlewood`, `InadmissibleOccurrences`, `LottPonagandla`, `CRT`)
- Status: Outside source, proved in Lean in Tau Ceti (no sorry, no axiom by text search); taken as named hypotheses.

### 144. `PrimePairsTauCeti` — prime pairs at any shift, uniformly (Tau Ceti)
Tau Ceti proves Selberg's upper bound for prime pairs in one uniform statement: there is one constant C such that, for every nonzero shift c and every bound x, the numbers n up to x with n and |n - c| both prime number at most C times the shift's correction factor (the product of (p - 1)/(p - 2) over the odd primes dividing c) times x over log squared x. One statement covers twin primes (shift 2), every even gap, and Goldbach pairs (shift N). The constant is shown only to exist. The statement is copied here word for word as a named hypothesis.
- Sources: [Tau Ceti, SelbergSieve/Prime/Pairs.lean](https://github.com/TauCetiProject/TauCeti/blob/main-2026-12-25/TauCeti/NumberTheory/SelbergSieve/Prime/Pairs.lean); [K. Ford, Sieve Methods Lecture Notes, Spring 2023](https://mail.ford126.web.illinois.edu/sieve2023.pdf)
- Lean (outside claims): `prime_pairs_le`; word for word from Tau Ceti at tag main-2026-12-25
- Rests on: Mathlib only (related: `SelbergTwinRails`, `GapPairs`, `GapConstant`, `Schnirelmann`)
- Status: Outside source, proved in Lean in Tau Ceti (no sorry, no axiom by text search); taken as named hypotheses.

### 145. `BrunSieveTauCeti` — Brun's combinatorial sieve brackets (Tau Ceti)
Tau Ceti proves Brun's combinatorial sieve inequalities: truncate inclusion-exclusion by keeping a divisor only when its prime factors, read from the largest down, pass size conditions set by a level y and a parameter beta, on the odd steps only (upper) or on the even steps only (lower). The odd-step truncation bounds the survivors from above, the even-step one from below, and, when the level is above 1, beta is at least 1 and every sifting prime is below the level, every kept divisor is below y. This is Brun's refined sieve, which truncates by the sizes of the prime factors; this network's BrunPureSieve truncates by their number. Definitions and statements are copied here word for word as named hypotheses.
- Sources: [Tau Ceti, SelbergSieve/Combinatorial.lean](https://github.com/TauCetiProject/TauCeti/blob/main-2026-12-25/TauCeti/NumberTheory/SelbergSieve/Combinatorial.lean); [Brun sieve](https://en.wikipedia.org/wiki/Brun_sieve)
- Lean (outside claims): `brun_upper`, `brun_lower`, `brun_support`; word for word from Tau Ceti at tag main-2026-12-25
- Rests on: Mathlib only (related: `BrunPureSieve`, `BrunTruncation`, `FundamentalLemma`)
- Status: Outside source, proved in Lean in Tau Ceti (no sorry, no axiom by text search); taken as named hypotheses.

### 146. `BrunTitchmarshTauCeti` — Brun-Titchmarsh in progressions (Tau Ceti)
Tau Ceti proves the Brun-Titchmarsh bound for primes in arithmetic progressions: there is one constant C such that for every cycle length k, every position a on that cycle and every x above k, the primes up to x at position a number at most C x divided by the totient of k times log(x/k). The position need not be coprime to k. With k = 6 it bounds each column 6n - 1 and 6n + 1. The constant is shown only to exist. The definition and statement are copied here word for word as a named hypothesis.
- Sources: [Tau Ceti, SelbergSieve/BrunTitchmarsh.lean](https://github.com/TauCetiProject/TauCeti/blob/main-2026-12-25/TauCeti/NumberTheory/SelbergSieve/BrunTitchmarsh.lean); [Tau Ceti, Chebyshev/ResidueClass.lean](https://github.com/TauCetiProject/TauCeti/blob/main-2026-12-25/TauCeti/NumberTheory/Chebyshev/ResidueClass.lean); [Brun-Titchmarsh theorem](https://en.wikipedia.org/wiki/Brun%E2%80%93Titchmarsh_theorem)
- Lean (outside claims): `prime_count_ap_le`; word for word from Tau Ceti at tag main-2026-12-25
- Rests on: Mathlib only (related: `BrunTitchmarshPNT`, `RailBrunTitchmarsh`)
- Status: Outside source, proved in Lean in Tau Ceti (no sorry, no axiom by text search); taken as named hypotheses.

### 147. `MertensTauCeti` — Mertens' third theorem, uniform (Tau Ceti)
Tau Ceti proves Mertens' third theorem in two forms: the share of numbers escaping every prime wheel up to x, times log x, tends to e to the minus Euler's constant; and, uniformly from x = 2 on, that share differs from e^(-gamma) / log x by at most a constant over log squared x. The share here is the product of (1 - 1/p) over the primes up to x. Statements are copied here word for word as named hypotheses.
- Sources: [Tau Ceti, Mertens/Basic.lean](https://github.com/TauCetiProject/TauCeti/blob/main-2026-12-25/TauCeti/NumberTheory/Mertens/Basic.lean); [Mertens' theorems](https://en.wikipedia.org/wiki/Mertens%27_theorems)
- Lean (outside claims): `mertens_third_limit`, `mertens_third_uniform`; word for word from Tau Ceti at tag main-2026-12-25
- Rests on: Mathlib only (related: `MertensThird`, `SmallWheelSurvivors`)
- Status: Outside source, proved in Lean in Tau Ceti (no sorry, no axiom by text search); taken as named hypotheses.

### 148. `ErdosRankin` — blocking a long run with one position per wheel (stage 1)
The wheel part of the Westzynthius-Erdős-Rankin construction (Ford Section 8.2.1). For the wheels up to x and the stretch from x + 1 to y: position 0 on the wheels up to w and on those from just above z to a quarter of x leaves only primes and numbers built from the wheels between w and z (when 4y is below (x + 1)(w + 1)); on each wheel some position holds at least its share of any set, so taking the busiest position wheel by wheel between w and z leaves at most the primes of the stretch times the product of (1 − 1/wheel); and any leftovers no more numerous than the wheels above a quarter of x can be covered one per wheel. So if the primes of the stretch times that product, plus the numbers of the stretch built from the wheels between w and z, are at most the number of primes above a quarter of x up to x, some setting of the wheels up to x blocks the whole stretch. All finite counting. Stage 2 is ErdosRankinBound (built).
- Lean: `best_position`, `greedy_sieve`, `survivor_structure`, `cover_leftovers`, `erdos_rankin_cover` (with `covers`, `primes_in`, `mid_smooth`)
- Rests on: Mathlib only (related: `BlockingRuns`, `LongGaps`, `SmoothNumbers`, `RandomRotation`)
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub Actions build, 2026-12-26). Stage 2 in ErdosRankinBound.

### 149. `MertensFirstTauCeti` — Mertens' first theorem, explicit (Tau Ceti)
Tau Ceti proves Mertens' first theorem with an explicit constant: for every x at least 1, the sum of log p / p over the primes up to x is at most log x + log 4 + 4. The statement is copied here word for word as a named hypothesis.
- Lean (outside claim): `mertens_first_upper`, word for word from Tau Ceti `Chebyshev.sum_primesLE_log_div_le` at tag main-2026-12-25
- Rests on: Mathlib only
- Status: Outside source, proved in Lean in Tau Ceti (no sorry, no axiom by text search); taken as a named hypothesis.

### 150. `BandSmoothCount` — few numbers are built only from mid-sized wheels
For prime wheels each at most z and at least 2e^t (with t positive, z at least 1 and 2t at most log z), the numbers up to Y built only from those wheels number at most Y times e to the (−(t/log z) log Y + the sum of 1/p + t e^t (1 + (log 4 + 4)/log z) + e^(2t) times the sum of 1/p²). Rankin's trick at the exponent 1 − t/log z, made explicit: on each wheel the factor 1/(1 − p^(t/log z − 1)) is at most e to the (1/p + (t/log z) e^t log p/p + e^(2t)/p²), and Mertens' first theorem adds up the middle terms. The count stage 2 of ErdosRankin needs for the numbers built from the middle wheels.
- Lean: `band_smooth_bound`; joined to the Tau Ceti outside claim as `band_smooth_bound_of_mertens_first`
- Rests on: `SmoothNumbers`, `MertensFirstTauCeti`
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub Actions build, 2026-12-27).

### 151. `ErdosRankinBound` — Rankin's bound for the longest blocked run (Erdős-Rankin, stage 2)
For all large x, some choice of one blocked position per wheel up to x blocks a run of at least x log x log log log x / (log log x)² / 4000 consecutive numbers, with the constant 1/4000 written into the claim: the blocked-run form, on the wheels, of Rankin's 1938 bound. BlockingRuns (related, not joined here) turns a blocked run into a lower bound for Jacobsthal's function of the primorial and for the largest gap between survivors. The sizes in ErdosRankin's construction: tiny wheels up to (log x)^20, middle wheels up to x^(log log log x / (10 log log x)), stretch up to x log x log log log x / (1000 (log log x)²). With V = x / log x: the primes left after the middle wheels are at most 0.26 V (prime number theorem and Mertens' third theorem), the numbers built from the middle wheels at most the stretch length over (log x)³ (BandSmoothCount), and the primes above a quarter of x at least 0.65 V. As proved, differs from Ford: the middle band stops at 1/10 of log log log x / log log x instead of 1/5, which lets BandSmoothCount use a simple choice of its parameter and only lowers the constant.
- Lean: `erdos_rankin_bound`; joined to the outside claims as `erdos_rankin_bound_of_outside` (PNT+'s prime number theorem and Mertens second, Tau Ceti's Mertens third and first)
- Rests on: `ErdosRankin`, `BandSmoothCount`, `PrimeNumberTheorem`, `MertensTauCeti`, `MertensSecond`
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub Actions build, 2026-12-27).

### 152. `ThreeKindTimes` — Geo's combined method: team times, prime times and field-size times (Lonely Runner)
The runner to be lonely stands still. Three kinds of time: a team time (a team of at least two runners held together), a prime time (prime denominator, the prime break-out) and a field-size time (denominator the number of runners). Open statements, never claimed, for speeds with no common factor: one of the three kinds always gives a lonely time (`three_kinds_cover`), and a prime time does whenever the number of runners is prime (`prime_field_prime_times`); checked by computer for fields of 3 to 8 runners with small speeds and no common factor, which is evidence, not proof. Proved: the team rule (a team is together exactly when the denominator divides the greatest common factor of its speed differences times the numerator), that sets with no common factor are enough (`common_factor_reduction`), and the steps from each open statement to the lonely-runner statement.
- Lean: `team_together_iff_reference`, `common_factor_reduction`, `three_kinds_cover_step`, `prime_times_step`; corollary in the proof file: `team_together_iff_dvd_gcd_mul`
- Rests on: `ModulusLift` (related: `PileUpLock`)
- Status: Clean. Proved; `#print axioms` shows only the standard three (GitHub Actions build, 2026-12-28). The two open statements are stated, never claimed.
