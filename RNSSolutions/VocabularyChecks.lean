/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.Tactic.NormNum            -- arithmetic with real numbers
import Mathlib.Tactic.Linarith           -- chaining inequalities
import Mathlib.Tactic.IntervalCases      -- splitting into the few small wheels
import RNSNetwork.Vocabulary
import RNSNetwork.Nodes.Admissibility.Conclusions
import RNSNetwork.Nodes.BrunTwinBound.Conclusions

/-!
# Checks for the shared definitions

Lean checks that a proof follows from a definition. It cannot check that the
definition says what was meant. A definition that is slightly wrong builds
cleanly and passes the error on to every node that uses it, so this file pins
each shared definition down with small cases worked out exactly.

Each check is chosen to fail for a specific wrong version of the definition,
and its docstring names that version. The idea comes from the "Checks" blocks
in the Tau Ceti roadmaps (`rdeager/TauCetiRoadmap`), for example
`SieveMethodsAndPrimePatterns` §4.1, where "{0, 2, 4} is not admissible"
carries the note that a definition checking only the wheel at 2 would accept
it.

The checks cover the definitions behind `Admissibility`, `SingularSeries` and
`HardyLittlewood`: `w`, `is_admissible`, `ap_offsets`,
`singular_series_factor` and `actual_tuple_count`. Where a check needs a
node's result, it takes that result as a named hypothesis, as the proof files
do; this file imports claims only, never proofs.

This file is not a node and draws no arrows.
-/

namespace RNS.VocabularyChecks

/-! ## `w`: how many positions of a wheel a pattern covers -/

/-- **Check.** The pattern {0, 3} has two offsets but both land on position 0 of the wheel of
size 3, so it covers one position. A definition that counted the offsets instead of the distinct
positions they land on would give 2. -/
theorem w_counts_positions_not_offsets : w ({0, 3} : Finset Nat) 3 = 1 := by
  -- Remainders 0 and 0 on division by 3: one position. Lean checks this by computation.
  decide +kernel

/-- **Check.** The pattern {0, 2, 4} lands on positions 0, 2 and 1 of the wheel of size 3, so it
covers all three. -/
theorem w_full_wheel : w ({0, 2, 4} : Finset Nat) 3 = 3 := by
  decide +kernel

/-- **Check.** The empty pattern covers no position of any wheel. -/
theorem w_empty_pattern : w (∅ : Finset Nat) 7 = 0 := by
  decide +kernel

/-! ## `is_admissible`: no wheel is completely covered -/

/-- **Check.** The empty pattern is admissible: it covers nothing, so every wheel keeps all its
positions free. -/
theorem admissible_empty_pattern : is_admissible (∅ : Finset Nat) := by
  unfold is_admissible
  intro p hp
  -- The empty pattern covers no position of this wheel ...
  have hcover : w (∅ : Finset Nat) p = 0 := by simp [w]
  rw [hcover]
  -- ... and every wheel has at least one position.
  exact hp.pos

/-- **Check.** The pattern {0, 1} covers both positions of the wheel of size 2, so it is not
admissible; one of any two neighbouring numbers is even. It fails at the wheel of size 2 and at no
other wheel, so a definition that skipped the wheel at 2 would accept it. A definition that asked
for at most as many covered positions as the wheel has (instead of strictly fewer) would accept
every pattern. -/
theorem not_admissible_zero_one : ¬ is_admissible ({0, 1} : Finset Nat) := by
  intro h
  -- Admissibility would leave a free position on the wheel of size 2.
  have hwheel := h 2 Nat.prime_two
  -- But 0 and 1 cover both of its positions. Lean checks this by computation.
  exact absurd hwheel (by decide +kernel)

/-- **Check.** The pattern {0, 2, 6, 8, 12} is admissible: it misses position 1 of the wheel of
size 2, position 1 of the wheel of size 3 and position 4 of the wheel of size 5, and five offsets
cannot cover all the positions of any larger wheel. Takes the node `Admissibility`'s
"only the small wheels need checking" as a named hypothesis. -/
theorem admissible_five_offsets_of_small_wheels
    (h_small : RNS.Admissibility.admissible_of_large_primes) :
    is_admissible ({0, 2, 6, 8, 12} : Finset Nat) := by
  -- Roadmap: reduce to the wheels no larger than five, then check each one by computation.
  unfold RNS.Admissibility.admissible_of_large_primes at h_small
  apply h_small
  intro p hp hle
  -- The pattern has five offsets, so only wheels up to five need checking.
  have hcard : ({0, 2, 6, 8, 12} : Finset Nat).card = 5 := by decide +kernel
  rw [hcard] at hle
  have htwo := hp.two_le
  -- Check the wheels of size 2, 3, 4 and 5 one at a time (4 is not a prime, but it passes too).
  interval_cases p
  all_goals decide +kernel

/-! ## `ap_offsets`: an evenly spaced run starting at 0 -/

/-- **Check.** The run with spacing 2 and three terms is 0, 2, 4: it starts at 0 and the second
number is the count of terms, not the last term. -/
theorem ap_offsets_spacing_two_three_terms : ap_offsets 2 3 = ({0, 2, 4} : Finset Nat) := by
  decide +kernel

/-- **Check.** A run with five terms has five offsets. A definition that ran from 0 up to and
including the count would give six. -/
theorem ap_offsets_five_terms_five_offsets : (ap_offsets 30 5).card = 5 := by
  decide +kernel

/-- **Check.** With spacing 0 every term is 0, so the run collapses to a single offset. This is
why `Admissibility.ap_offsets_admissible_iff` assumes a nonzero spacing. -/
theorem ap_offsets_zero_spacing_collapses : ap_offsets 0 3 = ({0} : Finset Nat) := by
  decide +kernel

/-- **Check.** A run with no terms has no offsets. -/
theorem ap_offsets_no_terms : ap_offsets 5 0 = (∅ : Finset Nat) := by
  decide +kernel

/-- **Check.** The run 0, 2, 4 is not admissible, as the Lagrange–Waring condition predicts: the
wheel of size 3 is no larger than the run's length and does not divide the spacing 2. -/
theorem ap_offsets_spacing_two_not_admissible : ¬ is_admissible (ap_offsets 2 3) := by
  intro h
  have hwheel := h 3 Nat.prime_three
  -- The three terms land on all three positions of the wheel of size 3.
  exact absurd hwheel (by decide +kernel)

/-! ## `singular_series_factor`: each wheel's correction to the naive guess -/

/-- **Check.** For the twin pattern the wheel of size 2 contributes a factor 2, the classical
factor in front of the twin prime constant. A definition that left out the wheel at 2, or that
counted offsets instead of covered positions, would not give 2. -/
theorem factor_twin_wheel_two : singular_series_factor ({0, 2} : Finset Nat) 2 = 2 := by
  -- The twin pattern covers one position of the wheel of size 2 and has two offsets.
  have hcover : w ({0, 2} : Finset Nat) 2 = 1 := by decide +kernel
  have hcard : ({0, 2} : Finset Nat).card = 2 := by decide +kernel
  unfold singular_series_factor
  rw [hcard, hcover]
  -- Two to the first, times one, over one squared.
  norm_num

/-- **Check.** For the twin pattern the wheel of size 3 contributes 3/4, which is one minus one
over (wheel minus one) squared: the wheel's factor in the twin prime constant. -/
theorem factor_twin_wheel_three : singular_series_factor ({0, 2} : Finset Nat) 3 = 3 / 4 := by
  have hcover : w ({0, 2} : Finset Nat) 3 = 2 := by decide +kernel
  have hcard : ({0, 2} : Finset Nat).card = 2 := by decide +kernel
  unfold singular_series_factor
  rw [hcard, hcover]
  norm_num

/-- **Check.** For the twin pattern the wheel of size 5 contributes 15/16, again one minus one
over (wheel minus one) squared. -/
theorem factor_twin_wheel_five : singular_series_factor ({0, 2} : Finset Nat) 5 = 15 / 16 := by
  have hcover : w ({0, 2} : Finset Nat) 5 = 2 := by decide +kernel
  have hcard : ({0, 2} : Finset Nat).card = 2 := by decide +kernel
  unfold singular_series_factor
  rw [hcard, hcover]
  norm_num

/-- **Check.** The pattern {0, 6} covers one position of the wheel of size 3, because the wheel
divides the gap, and the factor is 3/2. That is the twin factor 3/4 times 2, the extra factor
(wheel − 1)/(wheel − 2) that a wheel dividing the gap earns. A definition that used the number of
offsets in place of the covered positions would give 3/4 here, the same as for the twin pattern. -/
theorem factor_gap_six_wheel_three : singular_series_factor ({0, 6} : Finset Nat) 3 = 3 / 2 := by
  have hcover : w ({0, 6} : Finset Nat) 3 = 1 := by decide +kernel
  have hcard : ({0, 6} : Finset Nat).card = 2 := by decide +kernel
  unfold singular_series_factor
  rw [hcard, hcover]
  norm_num

/-- **Check.** A wheel that the pattern covers completely contributes a factor 0, so the
Hardy–Littlewood constant of an inadmissible pattern is 0: {0, 2, 4} on the wheel of size 3. -/
theorem factor_covered_wheel_zero : singular_series_factor ({0, 2, 4} : Finset Nat) 3 = 0 := by
  have hcover : w ({0, 2, 4} : Finset Nat) 3 = 3 := by decide +kernel
  have hcard : ({0, 2, 4} : Finset Nat).card = 3 := by decide +kernel
  unfold singular_series_factor
  rw [hcard, hcover]
  norm_num

/-- **Check.** The one-offset pattern {0} gets factor 1 from every wheel, so its Hardy–Littlewood
prediction is the bound over its logarithm: the prime number theorem. A definition whose powers
were off by one would not give 1 on every wheel. -/
theorem factor_single_offset_one (p : Nat) (hp : p.Prime) :
    singular_series_factor ({0} : Finset Nat) p = 1 := by
  -- One offset covers exactly one position of every wheel.
  have hcover : w ({0} : Finset Nat) p = 1 := by simp [w]
  have hcard : ({0} : Finset Nat).card = 1 := Finset.card_singleton 0
  -- The wheel minus one is positive, so it can be divided by.
  have hpos : (0 : ℝ) < (p : ℝ) - 1 := by
    have htwo : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  unfold singular_series_factor
  rw [hcard, hcover]
  -- The wheel to the power 0, times (wheel − 1), over (wheel − 1): that is 1.
  simp only [Nat.sub_self, pow_zero, one_mul, pow_one, Nat.cast_one, div_self hpos.ne']

/-! ## `actual_tuple_count`: starting numbers below the bound -/

/-- **Check.** The count runs over starting numbers from 0 up to but not including the bound:
below 7 the primes are 2, 3 and 5. A definition that included the bound would count 7 and give
4. -/
theorem tuple_count_bound_excluded : actual_tuple_count ({0} : Finset Nat) 7 = 3 := by
  decide +kernel

/-- **Check.** Below 8 the primes are 2, 3, 5 and 7. -/
theorem tuple_count_primes_below_eight : actual_tuple_count ({0} : Finset Nat) 8 = 4 := by
  decide +kernel

/-- **Check.** The count is of starting numbers, not of whole patterns below the bound: below 18
the twin starts are 3, 5, 11 and 17, and 17 counts although its partner 19 is past the bound. A
definition that required every member of the pattern below the bound would give 3. -/
theorem tuple_count_counts_starting_numbers : actual_tuple_count ({0, 2} : Finset Nat) 18 = 4 := by
  decide +kernel

/-- **Check.** The inadmissible pattern {0, 2, 4} occurs exactly once below 30, at 3, 5, 7: one of
any three such numbers is a multiple of 3, so it must be 3 itself. -/
theorem tuple_count_inadmissible_once : actual_tuple_count ({0, 2, 4} : Finset Nat) 30 = 1 := by
  decide +kernel

/-- **Check.** Two counts of twin primes in the network use different ranges.
`actual_tuple_count {0, 2}` counts starting numbers from 0 up to but not including the bound;
`BrunTwinBound.twin_prime_count` counts those from 1 up to and including it. Up to 5 they give 1
and 2 (the second also counts 5, 7). They never differ by more than one, so asymptotic statements
are unaffected, but the two cannot be swapped for each other exactly. -/
theorem tuple_count_and_twin_prime_count_ranges :
    actual_tuple_count ({0, 2} : Finset Nat) 5 = 1 ∧ RNS.BrunTwinBound.twin_prime_count 5 = 2 := by
  constructor
  · decide +kernel
  · decide +kernel

end RNS.VocabularyChecks

#print axioms RNS.VocabularyChecks.w_counts_positions_not_offsets
#print axioms RNS.VocabularyChecks.w_full_wheel
#print axioms RNS.VocabularyChecks.w_empty_pattern
#print axioms RNS.VocabularyChecks.admissible_empty_pattern
#print axioms RNS.VocabularyChecks.not_admissible_zero_one
#print axioms RNS.VocabularyChecks.admissible_five_offsets_of_small_wheels
#print axioms RNS.VocabularyChecks.ap_offsets_spacing_two_three_terms
#print axioms RNS.VocabularyChecks.ap_offsets_five_terms_five_offsets
#print axioms RNS.VocabularyChecks.ap_offsets_zero_spacing_collapses
#print axioms RNS.VocabularyChecks.ap_offsets_no_terms
#print axioms RNS.VocabularyChecks.ap_offsets_spacing_two_not_admissible
#print axioms RNS.VocabularyChecks.factor_twin_wheel_two
#print axioms RNS.VocabularyChecks.factor_twin_wheel_three
#print axioms RNS.VocabularyChecks.factor_twin_wheel_five
#print axioms RNS.VocabularyChecks.factor_gap_six_wheel_three
#print axioms RNS.VocabularyChecks.factor_covered_wheel_zero
#print axioms RNS.VocabularyChecks.factor_single_offset_one
#print axioms RNS.VocabularyChecks.tuple_count_bound_excluded
#print axioms RNS.VocabularyChecks.tuple_count_primes_below_eight
#print axioms RNS.VocabularyChecks.tuple_count_counts_starting_numbers
#print axioms RNS.VocabularyChecks.tuple_count_inadmissible_once
#print axioms RNS.VocabularyChecks.tuple_count_and_twin_prime_count_ranges
