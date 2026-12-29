/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List -- `List.prod_pos`
import Mathlib.Data.Nat.GCD.BigOperators                      -- `Nat.coprime_list_prod_left_iff`
import Mathlib.Data.Nat.Totient                               -- `Nat.totient_mul`
import Mathlib.Tactic.Push                                    -- `push Not`
import RNSNetwork.Nodes.WheelOrder.Conclusions

/-!
# Proofs for WheelOrder

Rests on no other node. Tactic proofs are copied from `rns_sieve_6.lean`,
Parts F and G; the only changes are an `unfold` of each stated claim, and
private helpers, and the count of open positions, which is Euler's function of
the cycle (Mathlib's `Nat.totient`).
-/

namespace RNS.WheelOrder

/-! ## Part F: ordered marginal wheel contributions -/

/-- **Key.** If a condition only looks at the position within a cycle of length M, it holds in the
cycle M × A exactly A times as often as in one copy of M. -/
private theorem card_filter_mod_mul (M A : Nat) (hM : 0 < M) (S : Finset Nat)
    (hS : ∀ r ∈ S, r < M) :
    ((Finset.range (M * A)).filter (fun k => k % M ∈ S)).card = S.card * A := by
  -- Pair each k with (its position r within M, which copy a it is in).
  have hbij : ((Finset.range (M * A)).filter (fun k => k % M ∈ S)).card
      = (S ×ˢ Finset.range A).card := by
    apply Finset.card_bij' (fun k _ => (k % M, k / M)) (fun ra _ => M * ra.2 + ra.1)
    -- Each counted k gives a pair with r in S and a below A:
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      obtain ⟨hklt, hkS⟩ := hk
      simp only [Finset.mem_product, Finset.mem_range]
      refine ⟨hkS, ?_⟩
      have hdm := Nat.div_add_mod k M
      -- the copy number is below A, since k is below M × A.
      by_contra hcon
      push Not at hcon
      have hge : M * A ≤ M * (k / M) := Nat.mul_le_mul_left M hcon
      omega
    -- Each pair (r, a) gives the number M a + r:
    · rintro ⟨r, a⟩ hra
      simp only [Finset.mem_product, Finset.mem_range] at hra
      obtain ⟨hrS, haA⟩ := hra
      have hrM : r < M := hS r hrS
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, ?_⟩
      -- it is below M × A,
      · have haA1 : a + 1 ≤ A := haA
        have : M * a + M ≤ M * A := by
          have := Nat.mul_le_mul_left M haA1
          omega
        omega
      -- and its position within M is r, which is in S.
      · have hmod : (M * a + r) % M = r := by
          have hcomm : M * a + r = r + a * M := by ring
          rw [hcomm, Nat.add_mul_mod_self_right]
          exact Nat.mod_eq_of_lt hrM
        rw [hmod]
        exact hrS
    -- Taking the pair and rebuilding gives back k,
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      have hdm := Nat.div_add_mod k M
      simp only
      omega
    -- and rebuilding and taking the pair gives back (r, a).
    · rintro ⟨r, a⟩ hra
      simp only [Finset.mem_product, Finset.mem_range] at hra
      obtain ⟨hrS, haA⟩ := hra
      have hrM : r < M := hS r hrS
      have hmod : (M * a + r) % M = r := by
        have hcomm : M * a + r = r + a * M := by ring
        rw [hcomm, Nat.add_mul_mod_self_right]
        exact Nat.mod_eq_of_lt hrM
      have hdiv : (M * a + r) / M = a := by
        have hcomm : M * a + r = r + a * M := by ring
        rw [hcomm, Nat.add_mul_div_right r a hM, Nat.div_eq_of_lt hrM]
        omega
      simp only [hmod, hdiv]
  -- So the count is |S| × A.
  rw [hbij, Finset.card_product, Finset.card_range]

/-- **Step.** In the cycle p × R, the multiples of p that avoid every wheel of `rest` match the
numbers below R that avoid every wheel of `rest` (divide by p). -/
private theorem card_multiples_avoid (p R : Nat) (hp : p.Prime) (rest : List Nat)
    (hrest_prime : ∀ s ∈ rest, s.Prime) (hpnr : p ∉ rest) :
    ((Finset.range (p * R)).filter (fun k => p ∣ k ∧ ∀ s ∈ rest, ¬ s ∣ k)).card
      = ((Finset.range R).filter (fun j => ∀ s ∈ rest, ¬ s ∣ j)).card := by
  -- The multiples of p that avoid the rest are p times the numbers below R that avoid the rest.
  have himg : (Finset.range (p * R)).filter (fun k => p ∣ k ∧ ∀ s ∈ rest, ¬ s ∣ k)
      = ((Finset.range R).filter (fun j => ∀ s ∈ rest, ¬ s ∣ j)).image (fun j => p * j) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    -- Two directions.
    constructor
    -- A multiple k = p j: j is below R,
    · rintro ⟨hklt, ⟨j, hjk⟩, hkavoid⟩
      refine ⟨j, ⟨?_, ?_⟩, hjk.symm⟩
      · have hplt : 0 < p := hp.pos
        rw [hjk] at hklt
        exact lt_of_mul_lt_mul_left hklt (Nat.zero_le p)
      -- and a wheel dividing j would divide p j.
      · intro s hs hsdvd
        apply hkavoid s hs
        rw [hjk]
        exact Dvd.dvd.mul_left hsdvd p
    -- Conversely p j is below p R,
    · rintro ⟨j, ⟨hjlt, hjavoid⟩, rfl⟩
      refine ⟨?_, ⟨j, rfl⟩, ?_⟩
      · exact (Nat.mul_lt_mul_left hp.pos).mpr hjlt
      -- and a wheel s of the rest dividing p j divides p or j;
      · intro s hs hsdvd
        have hsprime : s.Prime := hrest_prime s hs
        rcases hsprime.dvd_mul.mp hsdvd with hsp | hsj
        -- it cannot divide p (s would equal p, which is not in the rest),
        · exfalso
          rcases hp.eq_one_or_self_of_dvd s hsp with h1 | hspq
          · exact absurd h1 hsprime.one_lt.ne'
          · exact hpnr (hspq ▸ hs)
        -- and does not divide j.
        · exact hjavoid s hs hsj
  -- Multiplying by p does not merge numbers.
  rw [himg]
  apply Finset.card_image_of_injective
  intro a b hab
  exact Nat.eq_of_mul_eq_mul_left hp.pos hab

/-- **Routine.** Euler's function of a product of distinct primes is the product of (prime − 1). -/
private theorem totient_list_prod (l : List Nat) (hl : ∀ q ∈ l, q.Prime) (hnd : l.Nodup) :
    Nat.totient l.prod = (l.map (· - 1)).prod := by
  induction l with
  | nil => simp
  | cons q rest ih =>
    have hq : q.Prime := hl q List.mem_cons_self
    have hrest : ∀ s ∈ rest, s.Prime := fun s hs => hl s (List.mem_cons_of_mem q hs)
    obtain ⟨hqnr, hnd'⟩ := List.nodup_cons.mp hnd
    -- The new prime shares no factor with the product of the others.
    have hcop : q.Coprime rest.prod := Nat.coprime_list_prod_right_iff.mpr fun s hs =>
      (Nat.coprime_primes hq (hrest s hs)).mpr fun h => hqnr (by rw [h]; exact hs)
    rw [List.prod_cons, Nat.totient_mul hcop, Nat.totient_prime hq, List.map_cons, List.prod_cons,
      ih hrest hnd']

/-- **Key.** The open positions of a cycle of distinct prime wheels number the product of (wheel −
1): they are the numbers sharing no factor with the cycle, which Euler's function counts. -/
private theorem card_open_positions (l : List Nat) (hl : ∀ q ∈ l, q.Prime) (hnd : l.Nodup) :
    ((Finset.range l.prod).filter (fun x => ∀ q ∈ l, ¬ q ∣ x)).card = (l.map (· - 1)).prod := by
  rw [← totient_list_prod l hl hnd, Nat.totient_eq_card_coprime]
  refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
  rw [Nat.coprime_list_prod_left_iff]
  exact forall₂_congr fun q hq => ((hl q hq).coprime_iff_not_dvd).symm

/-- The claim `wheel_marginal_new_formula`: the first-time blocks of p are (earlier open positions) ×
(later sizes). -/
theorem wheel_marginal_new_formula_holds : wheel_marginal_new_formula := by
  intro before p after hp hbefore_prime hbefore_nodup hp_notin_before
  -- Name the products: earlier wheels Mb, later wheels Ab, and M = Mb × p.
  set Mb := before.prod with hMbdef
  set Ab := after.prod with hAbdef
  set M := Mb * p with hMdef
  -- Both are positive.
  have hMbpos : 0 < Mb := by
    rw [hMbdef]; exact List.prod_pos (fun q hq => (hbefore_prime q hq).pos)
  have hMpos : 0 < M := by rw [hMdef]; exact Nat.mul_pos hMbpos hp.pos
  -- The full cycle is M × Ab.
  have hprod_eq : (before ++ p :: after).prod = M * Ab := by
    rw [List.prod_append, List.prod_cons, hMdef, hMbdef, hAbdef]
    ring
  -- Let S′ be the first-time blocks of p within one cycle of length M.
  set S' : Finset Nat := (Finset.range M).filter (fun k => p ∣ k ∧ ∀ q ∈ before, ¬ q ∣ k)
    with hS'def
  have hS'lt : ∀ r ∈ S', r < M := by
    intro r hr
    rw [hS'def, Finset.mem_filter, Finset.mem_range] at hr
    exact hr.1
  -- Copying M a total of Ab times multiplies that count by Ab (the condition only looks at the
  -- position within M).
  have hblock := card_filter_mod_mul M Ab hMpos S' hS'lt
  have hpM : p ∣ M := by rw [hMdef]; exact Dvd.dvd.mul_left (dvd_refl p) Mb
  -- (p and the earlier wheels all divide M, so divisibility by them only depends on the position
  -- within M.)
  have hpred_eq : (Finset.range (M * Ab)).filter (fun k => k % M ∈ S')
      = (Finset.range (M * Ab)).filter (fun k => p ∣ k ∧ ∀ q ∈ before, ¬ q ∣ k) := by
    apply Finset.filter_congr
    intro k _
    rw [hS'def, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro h
      refine ⟨(Nat.dvd_mod_iff hpM).mp h.2.1, ?_⟩
      intro q hq hqdvd
      have hqM : q ∣ M := by
        rw [hMdef]; exact Dvd.dvd.mul_right (List.dvd_prod hq) p
      exact h.2.2 q hq ((Nat.dvd_mod_iff hqM).mpr hqdvd)
    · intro h
      refine ⟨Nat.mod_lt k hMpos, (Nat.dvd_mod_iff hpM).mpr h.1, ?_⟩
      intro q hq hqdvd
      have hqM : q ∣ M := by
        rw [hMdef]; exact Dvd.dvd.mul_right (List.dvd_prod hq) p
      exact h.2 q hq ((Nat.dvd_mod_iff hqM).mp hqdvd)
  rw [hpred_eq] at hblock
  -- Within one cycle M = p × Mb, the first-time blocks of p are p times the open positions of the
  -- earlier wheels,
  have hS'card : S'.card = (before.map (· - 1)).prod := by
    have h := card_multiples_avoid p Mb hp before hbefore_prime hp_notin_before
    have hMeq : M = p * Mb := by rw [hMdef]; ring
    rw [hS'def, hMeq, h]
    -- which number the product of (wheel − 1) over the earlier wheels.
    exact card_open_positions before hbefore_prime hbefore_nodup
  rw [hprod_eq, hblock, hS'card]

/-! ## Part G: the last-digit wheel -/

/-- The claim `prime_gt_five_digit_ok`. -/
theorem prime_gt_five_digit_ok_holds : prime_gt_five_digit_ok := by
  unfold prime_gt_five_digit_ok
  -- Take a prime above 5.
  intro p hp h_gt
  -- It is not even,
  have h2 : ¬ (2 ∣ p) := by
    intro hdvd
    rcases hp.eq_one_or_self_of_dvd 2 hdvd with h | h <;> omega
  -- and not a multiple of 5.
  have h5 : ¬ (5 ∣ p) := by
    intro hdvd
    rcases hp.eq_one_or_self_of_dvd 5 hdvd with h | h <;> omega
  -- "Digit ok" means ending in 1, 3, 7 or 9.
  unfold digit_ok
  simp only [Bool.or_eq_true, beq_iff_eq]
  -- The other last digits (0, 2, 4, 5, 6, 8) are even or multiples of 5.
  omega

/-- **Routine.** The finite check behind the gap claim: for each column, target digit and odd last
digit, one of the two candidate distances lands in a column. -/
private theorem wheel_gap_core (r6 r10 b : Nat) (hr10 : r10 < 10)
    (htrack : r6 = 1 ∨ r6 = 5) (hpar : r10 % 2 = 1)
    (hdigit : b = 1 ∨ b = 3 ∨ b = 7 ∨ b = 9) :
    (r6 + digit_gap r10 b) % 6 = 1 ∨ (r6 + digit_gap r10 b) % 6 = 5 ∨
    (r6 + digit_gap r10 b + 10) % 6 = 1 ∨ (r6 + digit_gap r10 b + 10) % 6 = 5 := by
  -- An odd last digit is 1, 3, 5, 7 or 9.
  have hr10' : r10 = 1 ∨ r10 = 3 ∨ r10 = 5 ∨ r10 = 7 ∨ r10 = 9 := by omega
  -- Check all 2 × 4 × 5 combinations directly.
  rcases htrack with rfl | rfl <;>
  rcases hdigit with rfl | rfl | rfl | rfl <;>
  rcases hr10' with rfl | rfl | rfl | rfl | rfl <;>
  decide

/-- The claim `wheel_gap_floor`. -/
theorem wheel_gap_floor_holds : wheel_gap_floor := by
  unfold wheel_gap_floor
  -- Take a column position n and a target digit b.
  intro n b htrack hdigit
  -- Write "in a column" as remainder 1 or 5 on division by 6.
  unfold is_candidate at htrack ⊢
  simp only [Bool.or_eq_true, beq_iff_eq] at htrack ⊢
  -- n's last digit is below 10,
  have hr10 : n % 10 < 10 := Nat.mod_lt n (by norm_num)
  -- n is odd (columns hold only odd numbers),
  have hn2 : n % 2 = 1 := by omega
  -- so its last digit is odd.
  have hpar : n % 10 % 2 = 1 := by omega
  -- The finite check applies to n's remainders on 6 and 10,
  have hcore := wheel_gap_core (n % 6) (n % 10) b hr10 htrack hpar hdigit
  -- and remainders of sums depend only on remainders of the parts.
  omega

end RNS.WheelOrder

#print axioms RNS.WheelOrder.wheel_marginal_new_formula_holds
#print axioms RNS.WheelOrder.prime_gt_five_digit_ok_holds
#print axioms RNS.WheelOrder.wheel_gap_floor_holds
