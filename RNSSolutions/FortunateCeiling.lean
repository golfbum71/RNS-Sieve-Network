/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.FortunateCeiling.Conclusions
import RNSNetwork.Nodes.ShieldCertificates.Conclusions
import Mathlib.Tactic.Positivity                  -- `Finset.prod_pos`
import Mathlib.Data.Nat.Prime.Basic               -- `Nat.not_prime_of_dvd_of_lt`
import Mathlib.Data.Nat.Prime.Infinite            -- `Nat.exists_infinite_primes`
import Mathlib.Data.Nat.PrimeFin                  -- `Nat.infinite_setOfPred_prime`
import Mathlib.Order.Lattice.Nat                  -- `Nat.sInf_mem`
import Mathlib.NumberTheory.LSeries.PrimesInAP    -- Dirichlet: `Nat.forall_exists_prime_gt_and_eq_mod`

/-!
# Proofs for FortunateCeiling

Imports claims only, never other nodes' proofs. The prime-below-the-ceiling
claims rest on `ShieldCertificates.window_prime_iff`, taken as a named
hypothesis; everything else rests on Mathlib only.

Built clean by `lake build RNSSolutions` on 2026-11-05; `#print axioms` shows only
the standard three.

Idea. Add a number above 1 to the cycle of the wheels below a bound. If the sum
is prime, a wheel dividing the number would divide the sum as well, and the sum
is bigger than the wheel, so no wheel divides it. Its smallest prime factor is
therefore at least the bound, so the number is at least the bound; below the
bound's square the window claim makes it prime; a composite one is at least
the square of its smallest prime factor; and below the bound's cube a composite
one is its smallest prime factor times a prime (the cofactor cannot be
composite, since then it would be at least the bound squared).

The proof that a suitable composite always exists for A038771 follows the
`a_n_exists` proof in DeepMind's `formal-conjectures` (`OEIS/38771.lean`),
which uses Mathlib's Dirichlet theorem.
-/

namespace RNS.FortunateCeiling

/-- **Routine.** The cycle of the wheels is positive. -/
private theorem cycle_pos (L : Nat) : 0 < primorial_modulus L := by
  unfold primorial_modulus
  apply Finset.prod_pos
  intro q hq
  unfold active_primes at hq
  exact (Finset.mem_filter.mp hq).2.pos

/-- The claim `shift_avoids_wheels`. -/
theorem shift_avoids_wheels_holds : shift_avoids_wheels := by
  -- Suppose a wheel q below L divided m.
  intro L m q hm hP hq hqL hdvd
  -- q is an active wheel,
  have hmem : q ∈ active_primes L := by
    unfold active_primes
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqL, hq⟩
  -- so it divides the cycle,
  have hqQ : q ∣ primorial_modulus L := by
    unfold primorial_modulus
    exact Finset.dvd_prod_of_mem id hmem
  -- hence the prime cycle + m,
  have hsum : q ∣ primorial_modulus L + m := Nat.dvd_add hqQ hdvd
  -- and q is at most the cycle.
  have hQ : q ≤ primorial_modulus L := Nat.le_of_dvd (cycle_pos L) hqQ
  -- A prime's divisors are 1 and itself; q is not 1 and is smaller than cycle + m. Contradiction.
  rcases hP.eq_one_or_self_of_dvd q hsum with h1 | h2
  · exact hq.one_lt.ne' h1
  · omega

/-- **Routine.**

Every prime factor of a shift that lands on a prime is at least the bound. -/
private theorem factor_ge (L m : Nat) (hm : 1 < m) (hP : (primorial_modulus L + m).Prime)
    (q : Nat) (hq : q.Prime) (hqm : q ∣ m) : L ≤ q := by
  -- A factor below L would be a wheel dividing m.
  by_contra h
  exact shift_avoids_wheels_holds L m q hm hP hq (by omega) hqm

/-- **Routine.** In particular the smallest prime factor of m is at least L. -/
private theorem minFac_ge (L m : Nat) (hm : 1 < m) (hP : (primorial_modulus L + m).Prime) :
    L ≤ m.minFac :=
  factor_ge L m hm hP _ (Nat.minFac_prime (by omega)) (Nat.minFac_dvd m)

/-- The claim `shift_prime_below_ceiling`, from `ShieldCertificates.window_prime_iff`. -/
theorem shift_prime_below_ceiling_step (h_win : RNS.ShieldCertificates.window_prime_iff) :
    shift_prime_below_ceiling := by
  -- Take m with cycle + m prime and m below L².
  intro L m hm hP hmL
  -- m is at least L (its smallest prime factor is).
  have hLm : L ≤ m := le_trans (minFac_ge L m hm hP) (Nat.minFac_le (by omega))
  -- Between L and L², m is prime exactly when no wheel below L divides it,
  refine (h_win L m hLm hmL).mpr ?_
  -- and no such wheel does (claim above).
  intro q hq hdq
  unfold active_primes at hq
  rcases Finset.mem_filter.mp hq with ⟨hqr, hqp⟩
  exact shift_avoids_wheels_holds L m q hm hP hqp (Finset.mem_range.mp hqr) hdq

/-- The claim `composite_shift_at_least_ceiling`. -/
theorem composite_shift_at_least_ceiling_holds : composite_shift_at_least_ceiling := by
  intro L m hm hnp hP
  -- The smallest prime factor of m is at least L,
  have h1 := minFac_ge L m hm hP
  -- and its square is at most m (m is composite),
  have h2 : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
  rw [pow_two] at h2
  -- so L² ≤ m.
  exact le_trans (Nat.mul_le_mul h1 h1) h2

/-- The claim `composite_shift_semiprime_below_cube`. -/
theorem composite_shift_semiprime_below_cube_holds : composite_shift_semiprime_below_cube := by
  intro L m hm hnp hP hcube
  -- Let p be the smallest prime factor of m; it is at least L.
  have hpP : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hpL : L ≤ m.minFac := minFac_ge L m hm hP
  -- Write m = p × r.
  obtain ⟨r, hr⟩ := Nat.minFac_dvd m
  generalize m.minFac = p at hr hpP hpL
  -- r is not 1 (m is composite),
  have hr1 : r ≠ 1 := by
    rintro rfl
    exact hnp (by rw [hr, mul_one]; exact hpP)
  -- nor 0.
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hr
    omega
  -- r is prime:
  have hrp : r.Prime := by
    by_contra hrp
    -- otherwise its smallest prime factor divides m,
    have hdm : r.minFac ∣ m := by
      rw [hr]
      exact Dvd.dvd.mul_left (Nat.minFac_dvd r) p
    -- so it is at least L,
    have hL2 : L ≤ r.minFac := factor_ge L m hm hP _ (Nat.minFac_prime hr1) hdm
    -- and its square is at most r,
    have hsq : r.minFac ^ 2 ≤ r := Nat.minFac_sq_le_self (by omega) hrp
    rw [pow_two] at hsq
    -- so r ≥ L²,
    have hLLr : L * L ≤ r := le_trans (Nat.mul_le_mul hL2 hL2) hsq
    -- and m = p r ≥ L³. Contradiction.
    have hbig : L * L * L ≤ m := by
      rw [hr, mul_assoc]
      exact Nat.mul_le_mul hpL hLLr
    exact absurd hcube (not_lt.mpr hbig)
  -- So m = p × r with both prime.
  rw [hr]
  exact Nat.Prime.mul_isAlmostPrime_two hpP hrp

/-- **Routine.**

The primes below the `k`-th prime (counting from 0) are exactly the first `k`. -/
private theorem active_primes_nth (k : Nat) :
    active_primes (Nat.nth Nat.Prime k) = (Finset.range k).image (Nat.nth Nat.Prime) := by
  -- q is a prime below the k-th prime exactly when it is the i-th prime for some i < k.
  ext q
  simp only [active_primes, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨hqk, hq⟩
    refine ⟨Nat.count Nat.Prime q, ?_, Nat.nth_count hq⟩
    have h := Nat.nth_count hq
    rw [← h] at hqk
    exact (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp hqk
  · rintro ⟨i, hik, rfl⟩
    exact ⟨(Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr hik,
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i⟩

/-- The claim `first_primes_eq_cycle`. -/
theorem first_primes_eq_cycle_holds : first_primes_eq_cycle := by
  intro k
  -- Different indices give different primes.
  have hinj : Set.InjOn (Nat.nth Nat.Prime) (Finset.range k : Set Nat) := by
    intro a _ b _ h
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h
  -- The wheels below the k-th prime are the first k primes; take the product.
  unfold primorial_modulus
  rw [active_primes_nth k, Finset.prod_image hinj]
  try rfl

/-- The claim `primorial_eq_cycle`. -/
theorem primorial_eq_cycle_holds : primorial_eq_cycle := by
  intro n
  -- Both are products over sets of primes; show the sets are the same.
  unfold primorial primorial_modulus active_primes
  refine Finset.prod_congr ?_ (fun _ _ => rfl)
  ext q
  simp only [Finset.mem_filter, Finset.mem_range]
  -- A prime at most the n-th prime is below the (n + 1)-th.
  constructor
  · rintro ⟨hq, hp⟩
    refine ⟨?_, hp⟩
    have hlt : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n + 1) :=
      (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr (by omega)
    omega
  -- A prime below the (n + 1)-th prime has index at most n, so it is at most the n-th prime.
  · rintro ⟨hq, hp⟩
    refine ⟨?_, hp⟩
    have h := Nat.nth_count hp
    rw [← h] at hq ⊢
    have hc : Nat.count Nat.Prime q < n + 1 :=
      (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp hq
    have hle : Nat.nth Nat.Prime (Nat.count Nat.Prime q) ≤ Nat.nth Nat.Prime n :=
      (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr (by omega)
    omega

/-! ## Fortune -/

/-- **Routine.** Some m above 1 makes Q + m prime (there are infinitely many primes). -/
private theorem shift_set_nonempty (Q : Nat) : {m : Nat | 1 < m ∧ (Q + m).Prime}.Nonempty := by
  obtain ⟨P, hP1, hP2⟩ := Nat.exists_infinite_primes (Q + 2)
  exact ⟨P - Q, show 1 < P - Q ∧ (Q + (P - Q)).Prime from
    ⟨by omega, by rwa [Nat.add_sub_of_le (show Q ≤ P by omega)]⟩⟩

/-- The claim `fortunate_spec`: the Fortunate number is the smallest such m, so it has the property. -/
theorem fortunate_spec_holds : fortunate_spec := by
  intro n
  exact Nat.sInf_mem (shift_set_nonempty (primorial (Nat.nth Nat.Prime n)))

/-- The claim `fortunate_at_least_next_prime`. -/
theorem fortunate_at_least_next_prime_holds : fortunate_at_least_next_prime := by
  intro n
  -- The Fortunate number is above 1 and lands on a prime,
  obtain ⟨h1, h2⟩ := fortunate_spec_holds n
  -- and the primorial is the cycle below the next prime,
  rw [primorial_eq_cycle_holds n] at h2
  -- so its smallest prime factor, and hence it, is at least the next prime.
  exact le_trans (minFac_ge _ _ h1 h2) (Nat.minFac_le (by omega))

/-- The claim `fortunate_prime_below_ceiling`, from `ShieldCertificates.window_prime_iff`. -/
theorem fortunate_prime_below_ceiling_step (h_win : RNS.ShieldCertificates.window_prime_iff) :
    fortunate_prime_below_ceiling := by
  intro n hlt
  -- The Fortunate number lands on a prime, and the primorial is the cycle below the next prime;
  obtain ⟨h1, h2⟩ := fortunate_spec_holds n
  rw [primorial_eq_cycle_holds n] at h2
  -- apply the claim about shifts below L².
  exact shift_prime_below_ceiling_step h_win _ _ h1 h2 hlt

/-- The claim `fortune_of_ceiling`, from the claim above. -/
theorem fortune_of_ceiling_step (h_win : RNS.ShieldCertificates.window_prime_iff) :
    fortune_of_ceiling := by
  intro h n
  exact fortunate_prime_below_ceiling_step h_win n (h n)

/-! ## OEIS A038771 -/

/-- **Routine.**

A composite number that lands on a prime always exists (Dirichlet's theorem),
following `a_n_exists` in `formal-conjectures`' `OEIS/38771.lean`. -/
private theorem composite_set_nonempty (Q : Nat) (hQ : 0 < Q) :
    {c : Nat | (1 < c ∧ ¬ c.Prime) ∧ (Q + c).Prime}.Nonempty := by
  -- Take a prime q above Q.
  obtain ⟨q, hqQ, hq⟩ := Nat.exists_infinite_primes (Q + 1)
  -- Q is invertible on q (q does not divide Q).
  have : NeZero q := ⟨hq.ne_zero⟩
  have hunit : IsUnit (Q : ZMod q) := by
    rw [ZMod.isUnit_iff_coprime]
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hq).2 ?_)
    intro hd
    have := Nat.le_of_dvd hQ hd
    omega
  -- Dirichlet: there is a prime p above Q + q with p ≡ Q on q.
  obtain ⟨p, hp, hpp, hpq⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunit (Q + q)
  -- Then q divides p − Q,
  have hdvd : q ∣ p - Q := by
    have h := (ZMod.natCast_eq_natCast_iff p Q q).1 hpq
    exact (Nat.modEq_iff_dvd' (by omega)).1 h.symm
  -- so p − Q is composite (a multiple of q and bigger than q), and Q + (p − Q) = p is prime.
  exact ⟨p - Q, show (1 < p - Q ∧ ¬ (p - Q).Prime) ∧ (Q + (p - Q)).Prime from
    ⟨⟨by omega, Nat.not_prime_of_dvd_of_lt hdvd hq.two_le (by omega)⟩,
      by rwa [Nat.add_sub_of_le (show Q ≤ p by omega)]⟩⟩

/-- The claim `smallest_composite_shift_spec`. -/
theorem smallest_composite_shift_spec_holds : smallest_composite_shift_spec := by
  intro n
  -- The product of the first n primes is positive,
  have hQ : 0 < ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i := by
    rw [first_primes_eq_cycle_holds n]
    exact cycle_pos _
  -- so a composite shift exists, and the smallest one has the property.
  exact Nat.sInf_mem (composite_set_nonempty _ hQ)

/-- The claim `smallest_composite_shift_floor`: apply the square bound for composite shifts. -/
theorem smallest_composite_shift_floor_holds : smallest_composite_shift_floor := by
  intro n
  obtain ⟨⟨h1, h2⟩, h3⟩ := smallest_composite_shift_spec_holds n
  rw [first_primes_eq_cycle_holds n] at h3
  exact composite_shift_at_least_ceiling_holds _ _ h1 h2 h3

/-- The claim `smallest_composite_shift_semiprime_below_cube`: apply the cube bound for composite
shifts. -/
theorem smallest_composite_shift_semiprime_below_cube_holds :
    smallest_composite_shift_semiprime_below_cube := by
  intro n hlt
  obtain ⟨⟨h1, h2⟩, h3⟩ := smallest_composite_shift_spec_holds n
  rw [first_primes_eq_cycle_holds n] at h3
  exact composite_shift_semiprime_below_cube_holds _ _ h1 h2 h3 hlt

/-- The claim `semiprime_conjecture_of_cube`, from the claim above. -/
theorem semiprime_conjecture_of_cube_holds : semiprime_conjecture_of_cube := by
  intro h n
  exact smallest_composite_shift_semiprime_below_cube_holds n (h n)

end RNS.FortunateCeiling

#print axioms RNS.FortunateCeiling.shift_avoids_wheels_holds
#print axioms RNS.FortunateCeiling.shift_prime_below_ceiling_step
#print axioms RNS.FortunateCeiling.composite_shift_at_least_ceiling_holds
#print axioms RNS.FortunateCeiling.composite_shift_semiprime_below_cube_holds
#print axioms RNS.FortunateCeiling.first_primes_eq_cycle_holds
#print axioms RNS.FortunateCeiling.primorial_eq_cycle_holds
#print axioms RNS.FortunateCeiling.fortunate_spec_holds
#print axioms RNS.FortunateCeiling.fortunate_at_least_next_prime_holds
#print axioms RNS.FortunateCeiling.fortunate_prime_below_ceiling_step
#print axioms RNS.FortunateCeiling.fortune_of_ceiling_step
#print axioms RNS.FortunateCeiling.smallest_composite_shift_spec_holds
#print axioms RNS.FortunateCeiling.smallest_composite_shift_floor_holds
#print axioms RNS.FortunateCeiling.smallest_composite_shift_semiprime_below_cube_holds
#print axioms RNS.FortunateCeiling.semiprime_conjecture_of_cube_holds
