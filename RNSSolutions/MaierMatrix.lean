/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.MaierMatrix.Conclusions
import Mathlib

/-!
# Proofs for MaierMatrix

Imports claims only, never other nodes' proofs. Rests on no other node.
`maier_irregularity` is cited, not proved.

Idea. The double count: both sides add 1 for each pair (row, column) whose
entry is prime; swap the order of the two sums. The row count: the entry map
`c ↦ r P + c` carries the prime entries of row `r` onto the primes of the
window, with inverse `n ↦ n − r P`. A prime `n` of the window has a surviving
column: a wheel dividing `n − r P` divides `n` (it divides `P`), so equals the
prime `n`; but every wheel is at most `P`, which is at most `r P`, below `n`.
-/

namespace RNS.MaierMatrix

/-- The claim `maier_column_identity`: row totals and column totals of a table agree. -/
theorem maier_column_identity_holds : maier_column_identity := by
  intro W rows U
  -- Write each count as a sum of 1s over the prime entries.
  simp only [Finset.card_filter]
  -- Swapping the order of a double sum does not change it.
  exact Finset.sum_comm

/-- The claim `maier_row_count`: the primes in row `r` are the primes of its window. -/
theorem maier_row_count_holds : maier_row_count := by
  -- Take the wheels (all prime), the row number (at least 1) and the window length.
  intro W r U hW hr
  -- The cycle length (product of the wheels) is positive ...
  have hPpos : 0 < W.prod id := Finset.prod_pos (fun q hq => (hW q hq).pos)
  -- ... every wheel divides it ...
  have hqP : ∀ q ∈ W, q ∣ W.prod id := fun q hq => Finset.dvd_prod_of_mem id hq
  -- ... and the row's starting point (row number × cycle length) is at least one cycle length.
  have hrP : W.prod id ≤ r * W.prod id := Nat.le_mul_of_pos_left _ hr
  -- Pair up the two sets: a survivor position `c` goes to the number row start + `c`; a window
  -- number `n` goes back to `n` − row start. Four checks follow.
  apply Finset.card_nbij' (fun c => r * W.prod id + c) (fun n => n - r * W.prod id)
  -- Check 1: a surviving position whose entry is prime lands in the window as a prime.
  · intro c hc
    simp only [Finset.mem_coe, survivors_upto, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_Ioc] at hc ⊢
    obtain ⟨⟨⟨h1, hU⟩, _⟩, hp⟩ := hc
    exact ⟨⟨by omega, by omega⟩, hp⟩
  -- Check 2: a prime in the window comes from a surviving position.
  · intro n hn
    simp only [Finset.mem_coe, survivors_upto, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_Ioc] at hn ⊢
    obtain ⟨⟨hlo, hhi⟩, hp⟩ := hn
    -- Undoing the shift gets back `n`.
    have hsum : r * W.prod id + (n - r * W.prod id) = n := by omega
    refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, by rw [hsum]; exact hp⟩
    -- Suppose a wheel divided the position; show that is impossible.
    intro q hq hdvd
    -- The wheel also divides the row start, so it divides `n`.
    have hqn : q ∣ n := by
      rw [← hsum]
      exact Nat.dvd_add (dvd_mul_of_dvd_right (hqP q hq) r) hdvd
    -- `n` is prime, so the wheel would equal `n` ...
    have hqeq : q = n := (Nat.prime_dvd_prime_iff_eq (hW q hq) hp).mp hqn
    -- ... but the wheel is at most the cycle length, which is below `n`. Contradiction.
    have hqle : q ≤ W.prod id := Nat.le_of_dvd hPpos (hqP q hq)
    omega
  -- Check 3: shifting then unshifting a position gives it back.
  · intro c _
    show r * W.prod id + c - r * W.prod id = c
    omega
  -- Check 4: unshifting then shifting a window number gives it back.
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hn
    show r * W.prod id + (n - r * W.prod id) = n
    omega

#print axioms RNS.MaierMatrix.maier_column_identity_holds
#print axioms RNS.MaierMatrix.maier_row_count_holds

end RNS.MaierMatrix
