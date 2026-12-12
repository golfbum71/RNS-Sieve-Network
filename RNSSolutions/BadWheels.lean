/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.BadWheels.Conclusions
import Mathlib

/-!
# Proofs for BadWheels

Imports claims only, never other nodes' proofs.

Idea. Work with divisibility by the wheel `p` in the integers. Two roots `r`
and `s` of one form give `p ∣ a·(r − s)`: either `p ∣ a`, and then `p ∣ b`
too, impossible when `a` and `b` share no factor, or `r` and `s` agree (both
are below `p`). A root exists when `p ∤ a`: take `−b/a` on the wheel. A common
root `r` of two forms gives `p ∣ a·(a'r + b') − a'·(ar + b) = a·b' − a'·b`;
conversely, when `p` divides that cross difference and not `a`, every root of
the first form is a root of the second. So the blocked positions are as many
as the forms exactly when no form loses its root and no two share one.
-/

namespace RNS.BadWheels

/-- **Routine.** "Remainder 0" and "divisible" mean the same thing, moved to whole numbers with
signs. -/
private theorem root_iff {a b p r : Nat} :
    (a * r + b) % p = 0 ↔ (p : ℤ) ∣ (a : ℤ) * r + b := by
  rw [← Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

/-- **Routine.** The blocked positions are the union of each form's roots on the wheel. -/
private theorem blocked_eq_biUnion (L : Finset (Nat × Nat)) (p : Nat) :
    blocked L p = L.biUnion (fun ℓ => form_roots ℓ p) := by
  ext r
  simp only [blocked, form_roots, Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro ⟨hr, ℓ, hℓ, h⟩
    exact ⟨ℓ, hℓ, hr, h⟩
  · rintro ⟨ℓ, hℓ, hr, h⟩
    exact ⟨hr, ℓ, hℓ, h⟩

/-- **Routine.**

A wheel dividing the leading coefficient of a primitive form blocks
nothing for it. -/
private theorem no_root_of_dvd {a b p r : Nat} (hp : p.Prime) (hcop : Nat.Coprime a b)
    (ha : (p : ℤ) ∣ a) (h : (p : ℤ) ∣ (a : ℤ) * r + b) : False := by
  -- p divides a·r + b and a·r, so it divides b,
  have hb : (p : ℤ) ∣ b := by
    have := dvd_sub h (dvd_mul_of_dvd_left ha (r : ℤ))
    simpa using this
  -- so p divides both a and b,
  have ha' : p ∣ a := by exact_mod_cast ha
  have hb' : p ∣ b := by exact_mod_cast hb
  -- hence their common factor, which is 1. Contradiction.
  have hg := Nat.dvd_gcd ha' hb'
  rw [Nat.Coprime.gcd_eq_one hcop] at hg
  exact hp.one_lt.ne' (Nat.dvd_one.mp hg)

/-- **Key.** A primitive form has at most one root below a prime wheel. -/
private theorem roots_subsingleton {a b p r s : Nat} (hp : p.Prime) (hcop : Nat.Coprime a b)
    (hr : r < p) (hs : s < p) (h1 : (p : ℤ) ∣ (a : ℤ) * r + b)
    (h2 : (p : ℤ) ∣ (a : ℤ) * s + b) : r = s := by
  -- The wheel is prime as a whole number with signs too.
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  -- p divides the difference of the two values, a × (r − s).
  have h3 : (p : ℤ) ∣ (a : ℤ) * ((r : ℤ) - s) := by
    have := dvd_sub h1 h2
    rwa [show (a : ℤ) * r + b - (a * s + b) = a * ((r : ℤ) - s) by ring] at this
  -- So p divides a or divides r − s.
  rcases hpZ.dvd_or_dvd h3 with ha | hrs
  -- Dividing a is impossible for a form with a root (lemma above).
  · exact (no_root_of_dvd hp hcop ha h1).elim
  -- Dividing r − s means r and s have the same remainder,
  · have hmod : s ≡ r [MOD p] := Nat.modEq_iff_dvd.mpr hrs
    unfold Nat.ModEq at hmod
    -- and both are below p, so r = s.
    rw [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hr] at hmod
    exact hmod.symm

/-- **Routine.** So each form has at most one root on the wheel. -/
private theorem roots_card_le_one {ℓ : Nat × Nat} {p : Nat} (hp : p.Prime)
    (hcop : Nat.Coprime ℓ.1 ℓ.2) : (form_roots ℓ p).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun r hr s hs => ?_
  simp only [form_roots, Finset.mem_filter, Finset.mem_range] at hr hs
  exact roots_subsingleton hp hcop hr.1 hs.1 (root_iff.mp hr.2) (root_iff.mp hs.2)

/-- **Step.** If the wheel does not divide the leading coefficient, the form has a root: −b / a on
the wheel. -/
private theorem root_exists {a b p : Nat} (hp : p.Prime) (ha : ¬ (p : ℤ) ∣ a) :
    ∃ r < p, (p : ℤ) ∣ (a : ℤ) * r + b := by
  -- Positions on the wheel form a field.
  have := Fact.mk hp
  -- a is not 0 on the wheel.
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h
    apply ha
    rw [ZMod.natCast_eq_zero_iff] at h
    exact_mod_cast h
  -- Use the position −b × a⁻¹.
  refine ⟨((-(b : ZMod p)) * (a : ZMod p)⁻¹).val, ZMod.val_lt _, ?_⟩
  -- Check: a × (−b / a) + b = 0 on the wheel.
  have key : ((a * ((-(b : ZMod p)) * (a : ZMod p)⁻¹).val + b : Nat) : ZMod p) = 0 := by
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
    have hinv : (a : ZMod p) * (a : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ ha0
    linear_combination (-(b : ZMod p)) * hinv
  rw [ZMod.natCast_eq_zero_iff] at key
  exact_mod_cast key

/-- **Step.** So such a form has exactly one root. -/
private theorem roots_card_eq_one {ℓ : Nat × Nat} {p : Nat} (hp : p.Prime)
    (hcop : Nat.Coprime ℓ.1 ℓ.2) (ha : ¬ (p : ℤ) ∣ ℓ.1) : (form_roots ℓ p).card = 1 := by
  -- It has a root,
  obtain ⟨r, hr, hroot⟩ := root_exists (b := ℓ.2) hp ha
  have hpos : 0 < (form_roots ℓ p).card := Finset.card_pos.mpr
    ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, root_iff.mpr hroot⟩⟩
  -- and at most one.
  have := roots_card_le_one hp hcop
  omega

/-- **Key.** Two forms sharing a root on a wheel force the wheel to divide their cross difference
a·b′ − a′·b. -/
private theorem cross_of_common {a b a' b' p r : Nat} (h1 : (p : ℤ) ∣ (a : ℤ) * r + b)
    (h2 : (p : ℤ) ∣ (a' : ℤ) * r + b') : (p : ℤ) ∣ (a : ℤ) * b' - (a' : ℤ) * b := by
  -- a × (a′r + b′) − a′ × (a r + b) = a b′ − a′ b.
  have := dvd_sub (dvd_mul_of_dvd_right h2 (a : ℤ)) (dvd_mul_of_dvd_right h1 (a' : ℤ))
  rwa [show (a : ℤ) * (a' * r + b') - a' * (a * r + b) = a * b' - a' * b by ring] at this

/-- **Key.** Conversely, if the wheel divides the cross difference and not a, a root of the first
form is a root of the second. -/
private theorem root_transfer {a b a' b' p r : Nat} (hpZ : Prime (p : ℤ)) (ha : ¬ (p : ℤ) ∣ a)
    (hc : (p : ℤ) ∣ (a : ℤ) * b' - (a' : ℤ) * b) (h1 : (p : ℤ) ∣ (a : ℤ) * r + b) :
    (p : ℤ) ∣ (a' : ℤ) * r + b' := by
  -- a × (a′r + b′) = a′ × (a r + b) + (a b′ − a′ b), both terms divisible by p.
  have h : (p : ℤ) ∣ (a : ℤ) * ((a' : ℤ) * r + b') := by
    have := dvd_add (dvd_mul_of_dvd_right h1 (a' : ℤ)) hc
    rwa [show (a' : ℤ) * (a * r + b) + (a * b' - a' * b) = a * (a' * r + b') by ring] at this
  -- p does not divide a, so it divides a′r + b′.
  exact (hpZ.dvd_or_dvd h).resolve_left ha

/-- The claim `blocked_le_card`. -/
theorem blocked_le_card_holds : blocked_le_card := by
  intro L p hp hcop
  -- The blocked positions are the union of the forms' roots,
  rw [blocked_eq_biUnion]
  -- whose size is at most the sum of their sizes,
  refine Finset.card_biUnion_le.trans ?_
  -- each at most 1.
  calc ∑ ℓ ∈ L, (form_roots ℓ p).card ≤ ∑ ℓ ∈ L, 1 :=
        Finset.sum_le_sum (fun ℓ hℓ => roots_card_le_one hp (hcop ℓ hℓ))
    _ = L.card := by simp

/-- The claim `blocked_eq_card_iff`. -/
theorem blocked_eq_card_iff_holds : blocked_eq_card_iff := by
  intro L p hp hcop
  -- The wheel is prime as a whole number with signs.
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  -- Write the blocked positions as the union of the forms' roots.
  rw [blocked_eq_biUnion]
  -- Two directions.
  constructor
  -- Suppose exactly one position per form is blocked, but the wheel divides the bad product.
  · intro hcard hdvd
    -- Then some form's roots are already covered by the other forms:
    obtain ⟨ℓ, hℓ, hsub⟩ : ∃ ℓ ∈ L,
        form_roots ℓ p ⊆ (L.erase ℓ).biUnion (fun m => form_roots m p) := by
      unfold bad_product at hdvd
      -- the wheel divides a leading coefficient or a cross difference.
      rcases hpZ.dvd_or_dvd hdvd with h | h
      -- Leading coefficient: that form has no root at all.
      · obtain ⟨ℓ, hℓ, ha⟩ := hpZ.exists_mem_finset_dvd h
        refine ⟨ℓ, hℓ, fun r hr => ?_⟩
        simp only [form_roots, Finset.mem_filter, Finset.mem_range] at hr
        exact (no_root_of_dvd hp (hcop ℓ hℓ) ha (root_iff.mp hr.2)).elim
      -- Cross difference of forms e₁ and e₂:
      · obtain ⟨e, he, hc⟩ := hpZ.exists_mem_finset_dvd h
        obtain ⟨he1, he2, hne⟩ := Finset.mem_offDiag.mp he
        refine ⟨e.1, he1, fun r hr => ?_⟩
        simp only [form_roots, Finset.mem_filter, Finset.mem_range] at hr
        -- if the wheel divides e₁'s leading coefficient, e₁ has no root;
        by_cases ha : (p : ℤ) ∣ (e.1.1 : ℤ)
        · exact (no_root_of_dvd hp (hcop e.1 he1) ha (root_iff.mp hr.2)).elim
        -- otherwise e₁'s root is also a root of e₂ (lemma above).
        · refine Finset.mem_biUnion.mpr ⟨e.2, Finset.mem_erase.mpr ⟨hne.symm, he2⟩, ?_⟩
          simp only [form_roots, Finset.mem_filter, Finset.mem_range]
          exact ⟨hr.1, root_iff.mpr (root_transfer hpZ ha
            (show (p : ℤ) ∣ (e.1.1 : ℤ) * e.2.2 - (e.2.1 : ℤ) * e.1.2 from hc) (root_iff.mp hr.2))⟩
    -- So dropping that form does not change the union,
    have hU : L.biUnion (fun m => form_roots m p) =
        (L.erase ℓ).biUnion (fun m => form_roots m p) := by
      conv_lhs => rw [← Finset.insert_erase hℓ]
      rw [Finset.biUnion_insert]
      ext r
      constructor
      · intro h
        rcases Finset.mem_union.mp h with h | h
        · exact hsub h
        · exact h
      · intro h
        exact Finset.mem_union_right _ h
    -- and the rest block at most one position per form,
    have hle : ((L.erase ℓ).biUnion (fun m => form_roots m p)).card ≤ (L.erase ℓ).card := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ m ∈ L.erase ℓ, (form_roots m p).card ≤ ∑ m ∈ L.erase ℓ, 1 :=
            Finset.sum_le_sum (fun m hm => roots_card_le_one hp (hcop m (Finset.mem_of_mem_erase hm)))
        _ = (L.erase ℓ).card := by simp
    -- giving fewer than one per form overall. Contradiction.
    rw [hU] at hcard
    have herase := Finset.card_erase_of_mem hℓ
    have hpos : 0 < L.card := Finset.card_pos.mpr ⟨ℓ, hℓ⟩
    omega
  -- Conversely, suppose the wheel does not divide the bad product.
  · intro hndvd
    -- It divides no leading coefficient (each divides the bad product),
    have hna : ∀ ℓ ∈ L, ¬ (p : ℤ) ∣ (ℓ.1 : ℤ) := by
      intro ℓ hℓ h
      apply hndvd
      unfold bad_product
      exact dvd_mul_of_dvd_left (dvd_trans h (Finset.dvd_prod_of_mem (fun m => (m.1 : ℤ)) hℓ)) _
    -- and no cross difference.
    have hnc : ∀ ℓ ∈ L, ∀ ℓ' ∈ L, ℓ ≠ ℓ' → ¬ (p : ℤ) ∣ cross ℓ ℓ' := by
      intro ℓ hℓ ℓ' hℓ' hne h
      apply hndvd
      unfold bad_product
      exact dvd_mul_of_dvd_right (dvd_trans h (Finset.dvd_prod_of_mem (fun e => cross e.1 e.2) (a := (ℓ, ℓ'))
        (Finset.mem_offDiag.mpr ⟨hℓ, hℓ', hne⟩))) _
    -- So the roots are disjoint, one per form:
    rw [Finset.card_biUnion]
    -- each form has exactly one root,
    · calc ∑ ℓ ∈ L, (form_roots ℓ p).card = ∑ ℓ ∈ L, 1 :=
            Finset.sum_congr rfl (fun ℓ hℓ => roots_card_eq_one hp (hcop ℓ hℓ) (hna ℓ hℓ))
        _ = L.card := by simp
    -- and no two forms share a root (a shared root would make the wheel divide their cross
    -- difference).
    · intro ℓ hℓ ℓ' hℓ' hne
      show Disjoint (form_roots ℓ p) (form_roots ℓ' p)
      rw [Finset.disjoint_left]
      intro r hr hr'
      simp only [form_roots, Finset.mem_filter, Finset.mem_range] at hr hr'
      exact hnc ℓ (Finset.mem_coe.mp hℓ) ℓ' (Finset.mem_coe.mp hℓ') hne
        (cross_of_common (root_iff.mp hr.2) (root_iff.mp hr'.2))

/-- The claim `twin_columns_bad_wheels`, from the two claims above. -/
theorem twin_columns_bad_wheels_holds : twin_columns_bad_wheels := by
  intro p hp
  -- Both forms are primitive.
  have hcop : ∀ ℓ ∈ ({(6, 5), (6, 7)} : Finset (Nat × Nat)), Nat.Coprime ℓ.1 ℓ.2 := by decide
  -- The bad product of the pattern is −5184 = −(2⁶ × 3⁴).
  have hE : bad_product {(6, 5), (6, 7)} = -5184 := by decide
  -- There are two forms.
  have hcardL : ({(6, 5), (6, 7)} : Finset (Nat × Nat)).card = 2 := by decide
  -- At most two positions are blocked,
  have hle := blocked_le_card_holds _ p hp hcop
  -- and exactly two unless the wheel divides −5184.
  have hiff := blocked_eq_card_iff_holds _ p hp hcop
  rw [hE, hcardL] at hiff
  rw [hcardL] at hle
  -- A prime divides −5184 exactly when it is 2 or 3:
  have hdiv : (p : ℤ) ∣ -5184 ↔ p = 2 ∨ p = 3 := by
    rw [dvd_neg, show (5184 : ℤ) = ((5184 : Nat) : ℤ) by norm_num, Int.natCast_dvd_natCast]
    constructor
    · intro h
      -- 5184 = 2⁶ × 3⁴, so a prime dividing it divides 2 or 3.
      rw [show (5184 : Nat) = 2 ^ 6 * 3 ^ 4 by norm_num] at h
      rcases (Nat.Prime.dvd_mul hp).mp h with h2 | h3
      · left
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
      · right
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3)
    · rintro (rfl | rfl) <;> norm_num
  -- Two directions.
  constructor
  -- Fewer than two blocked: the wheel must divide the bad product, so it is 2 or 3.
  · intro hlt
    apply hdiv.mp
    by_contra hn
    have := hiff.mpr hn
    omega
  -- 2 or 3: it divides the bad product, so fewer than two are blocked.
  · intro h23
    have hd := hdiv.mpr h23
    have hne : (blocked {(6, 5), (6, 7)} p).card ≠ 2 := fun h => hiff.mp h hd
    omega

/-- The claim `divisors_pairwise_coprime` (Ford, Lemma 7.7). -/
theorem divisors_pairwise_coprime_holds : divisors_pairwise_coprime := by
  intro L n d hd hcopE ℓ hℓ ℓ' hℓ' hne
  -- Show any prime q dividing both divisors leads to a contradiction.
  apply Nat.coprime_of_dvd
  intro q hq hq1 hq2
  -- q divides both forms' values at n,
  have h1 : (q : ℤ) ∣ (ℓ.1 : ℤ) * n + ℓ.2 := by
    have := dvd_trans hq1 (hd ℓ hℓ); exact_mod_cast this
  have h2 : (q : ℤ) ∣ (ℓ'.1 : ℤ) * n + ℓ'.2 := by
    have := dvd_trans hq2 (hd ℓ' hℓ'); exact_mod_cast this
  -- so it divides their cross difference (lemma above),
  have hc : (q : ℤ) ∣ cross ℓ ℓ' := cross_of_common h1 h2
  -- and hence the bad product,
  have hE : (q : ℤ) ∣ bad_product L := by
    unfold bad_product
    exact dvd_mul_of_dvd_right (dvd_trans hc (Finset.dvd_prod_of_mem (fun e => cross e.1 e.2) (a := (ℓ, ℓ'))
      (Finset.mem_offDiag.mpr ⟨hℓ, hℓ', hne⟩))) _
  have hE' : q ∣ (bad_product L).natAbs := Int.natCast_dvd.mp hE
  -- so q divides both the first divisor and the bad product,
  have hg := Nat.dvd_gcd hq1 hE'
  -- whose common factor is 1. Contradiction.
  rw [Nat.Coprime.gcd_eq_one (hcopE ℓ hℓ)] at hg
  exact hq.one_lt.ne' (Nat.dvd_one.mp hg)

#print axioms RNS.BadWheels.blocked_le_card_holds
#print axioms RNS.BadWheels.blocked_eq_card_iff_holds
#print axioms RNS.BadWheels.twin_columns_bad_wheels_holds
#print axioms RNS.BadWheels.divisors_pairwise_coprime_holds

end RNS.BadWheels
