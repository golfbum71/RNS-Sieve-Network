/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.BuchstabIdentity.Conclusions
import RNSSolutions.Shared.SurvivorFacts
import Mathlib

/-!
# Proofs for BuchstabIdentity

Imports claims only, never other nodes' proofs. Rests on no other node.

Idea. Legendre's recurrence: split the survivors of the old wheels by whether
the new prime divides them. Those it does not divide are the survivors of all
the wheels. Those it divides are the new prime times a number up to the bound
divided by the prime; that number survives the old wheels, because a prime
wheel dividing the product divides one of the two factors and is not the new
prime. Dividing by the new prime and multiplying back is the bijection.

Buchstab's identity and the product form: add the new wheels one at a time,
largest last, using the recurrence (or the product rule) at each step.

The weighted claims carry a weight on every position and a fixed factor; the
iterated form applies Buchstab's identity round after round. The weighted
claims are proved first, and the counting claims are their case with every
weight 1 and factor 1. The product form is Mathlib's.
-/

namespace RNS.BuchstabIdentity

/-- **Routine.** Taking the members below the largest one gives back the set without it. -/
private theorem filter_insert_max {E : Finset Nat} {a : Nat} (hlt : ∀ x ∈ E, x < a) :
    (insert a E).filter (fun r => r < a) = E := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨hx | hx, hxa⟩
    · subst hx; exact absurd hxa (lt_irrefl _)
    · exact hx
  · intro hx
    exact ⟨Or.inr hx, hlt x hx⟩

/-- **Routine.** Below a member q of E, adding the larger number a changes nothing. -/
private theorem filter_insert_lt {E : Finset Nat} {a q : Nat} (hlt : ∀ x ∈ E, x < a)
    (hq : q ∈ E) : (insert a E).filter (fun r => r < q) = E.filter (fun r => r < q) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨hx | hx, hxq⟩
    · subst hx; exact absurd (lt_trans hxq (hlt q hq)) (lt_irrefl _)
    · exact ⟨hx, hxq⟩
  · rintro ⟨hx, hxq⟩
    exact ⟨Or.inr hx, hxq⟩

/-! ## Weights, a fixed factor, and the iterated form

The weighted recurrence is the shared Meissel identity, with each survivor
carrying its weight. Legendre's
identity follows by adding the wheels one at a time. Buchstab's identity
follows as before, adding the new wheels largest last. The iterated form
applies Buchstab's identity to every term of the last round, and regroups the
results: a set of `k` new wheels together with a further new wheel below all
of them is the same thing as a set of `k + 1` new wheels, listed by its
smallest member.
-/

/-- The claim `weighted_legendre_recurrence`: the shared Meissel identity, with value `w (d k)` on
each number `k`. -/
theorem weighted_legendre_recurrence_holds : weighted_legendre_recurrence := by
  intro M _ w W q d N hW hq hqW
  have h := RNS.SurvivorFacts.sum_one_wheel_removed (fun k => w (d * k)) W q N hq hW hqW
  simp only [← mul_assoc] at h
  exact h

/-- The claim `weighted_legendre`. -/
theorem weighted_legendre_holds : weighted_legendre := by
  intro M _ w W
  -- Add the wheels one at a time.
  induction W using Finset.induction_on with
  -- No wheels: every position from 1 to N survives.
  | empty =>
    intro d N _
    have hs : survivors_upto (∅ : Finset Nat) N = Finset.Icc 1 N := by
      ext k
      simp [survivors_upto]
    simp [weighted_survivors, hs]
  -- Adding a wheel a.
  | insert a s has ih =>
    intro d N hW
    have hs : ∀ r ∈ s, r.Prime := fun r hr => hW r (Finset.mem_insert_of_mem hr)
    have ha : a.Prime := hW a (Finset.mem_insert_self a s)
    -- The recurrence for adding a.
    have hrec := weighted_legendre_recurrence_holds M w s a d N hs ha has
    -- The choices that include a are the choices from s, with a added: they give minus the
    -- weighted survivors of s with factor d a up to N / a.
    have h2 : ∑ t ∈ s.powerset, ((-1 : ℤ) ^ (insert a t).card) •
        ∑ m ∈ Finset.Icc 1 (N / (insert a t).prod id), w (d * (insert a t).prod id * m) =
        -(weighted_survivors w s (d * a) (N / a)) := by
      rw [ih (d * a) (N / a) hs, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun t ht => ?_)
      have hat : a ∉ t := fun h => has (Finset.mem_powerset.mp ht h)
      rw [Finset.card_insert_of_notMem hat, Finset.prod_insert hat, pow_succ, mul_neg_one,
        neg_zsmul, Nat.div_div_eq_div_mul, id_eq, ← mul_assoc d a]
    -- The choices from s give the weighted survivors of s, by induction.
    rw [Finset.sum_powerset_insert has, ← ih d N hs, h2, ← sub_eq_add_neg]
    exact eq_sub_of_add_eq hrec

/-- The claim `weighted_buchstab`. -/
theorem weighted_buchstab_holds : weighted_buchstab := by
  intro M _ w W E d N hW hE hWE
  -- Add the new wheels one at a time, largest last.
  induction E using Finset.induction_on_max with
  -- No new wheels: nothing to subtract.
  | empty => simp
  -- Adding a new wheel a, larger than all of E so far.
  | insert a E hlt ih =>
    have hE' : ∀ r ∈ E, r.Prime := fun r hr => hE r (Finset.mem_insert_of_mem hr)
    have hWE' : Disjoint W E := Finset.disjoint_of_subset_right (Finset.subset_insert a E) hWE
    have haE : a ∉ E := fun h => lt_irrefl a (hlt a h)
    have haW : a ∉ W := fun h => Finset.disjoint_left.mp hWE h (Finset.mem_insert_self a E)
    have ha : a.Prime := hE a (Finset.mem_insert_self a E)
    have hWEp : ∀ r ∈ W ∪ E, r.Prime := fun r hr =>
      (Finset.mem_union.mp hr).elim (hW r) (hE' r)
    have haWE : a ∉ W ∪ E := fun h => (Finset.mem_union.mp h).elim haW haE
    -- The weighted recurrence for adding a to W ∪ E.
    have hrec := weighted_legendre_recurrence_holds M w (W ∪ E) a d N hWEp ha haWE
    -- For the old new wheels, adding a (the largest) does not change "the new wheels smaller
    -- than q".
    have hsum : ∑ q ∈ E,
        weighted_survivors w (W ∪ (insert a E).filter (fun r => r < q)) (d * q) (N / q) =
        ∑ q ∈ E, weighted_survivors w (W ∪ E.filter (fun r => r < q)) (d * q) (N / q) :=
      Finset.sum_congr rfl (fun q hq => by rw [filter_insert_lt hlt hq])
    -- a's term has all of E as "the new wheels smaller than a".
    rw [Finset.union_insert, Finset.sum_insert haE, filter_insert_max hlt, hsum,
      eq_sub_of_add_eq hrec, ih hE' hWE']
    abel

/-- **Routine.** Listing a set of `k + 1` wheels by its smallest member and the other `k`: the
sets of `k` wheels, each with one more wheel below all of them, are the sets of `k + 1` wheels. -/
private theorem sum_powersetCard_succ {M : Type} [AddCommMonoid M] (E : Finset Nat) (k : Nat)
    (f : Finset Nat → M) :
    ∑ T ∈ E.powersetCard k, ∑ q ∈ E.filter (fun q => ∀ t ∈ T, q < t), f (insert q T) =
      ∑ T ∈ E.powersetCard (k + 1), f T := by
  -- A set of k + 1 wheels has a smallest member.
  have hne : ∀ T ∈ E.powersetCard (k + 1), T.Nonempty := fun T hT =>
    Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hT).2]; omega)
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => insert x.2 x.1)
    (fun T hT => ⟨T.erase (T.min' (hne T hT)), T.min' (hne T hT)⟩) ?_ ?_ ?_ ?_ ?_
  -- k wheels and one more below them make k + 1 wheels;
  · rintro ⟨T, q⟩ hx
    try dsimp only
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_filter] at hx
    obtain ⟨⟨hTE, hTk⟩, hqE, hqT⟩ := hx
    have hqT' : q ∉ T := fun h => lt_irrefl q (hqT q h)
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.insert_subset hqE hTE, by rw [Finset.card_insert_of_notMem hqT', hTk]⟩
  -- k + 1 wheels without their smallest make k wheels, all above the smallest;
  · intro T hT
    try dsimp only
    have hm := Finset.min'_mem T (hne T hT)
    rw [Finset.mem_powersetCard] at hT
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_filter]
    refine ⟨⟨(Finset.erase_subset _ _).trans hT.1, ?_⟩, hT.1 hm, fun t ht => ?_⟩
    · rw [Finset.card_erase_of_mem hm, hT.2, Nat.add_sub_cancel]
    · have h := Finset.mem_erase.mp ht
      exact lt_of_le_of_ne (Finset.min'_le T t h.2) (Ne.symm h.1)
  -- adding a wheel below all of T and taking the smallest away gives back T and that wheel;
  · rintro ⟨T, q⟩ hx
    try dsimp only
    simp only [Finset.mem_sigma, Finset.mem_filter] at hx
    have hqT' : q ∉ T := fun h => lt_irrefl q (hx.2.2 q h)
    have hmin : ∀ H, (insert q T).min' H = q := fun H =>
      (Finset.min'_eq_iff (insert q T) H q).mpr ⟨Finset.mem_insert_self q T, fun b hb => by
        rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact le_rfl
        · exact le_of_lt (hx.2.2 b hb')⟩
    rw [hmin, Finset.erase_insert hqT']
  -- taking the smallest away and putting it back gives back the set;
  · intro T hT
    exact Finset.insert_erase (Finset.min'_mem T (hne T hT))
  -- and the terms are the same.
  · intro x _
    rfl

/-- The claim `weighted_buchstab_iterate`. -/
theorem weighted_buchstab_iterate_holds : weighted_buchstab_iterate := by
  intro M _ w W E d N k hW hE hWE
  induction k with
  -- No rounds: the single set of no new wheels leaves all the new wheels in place.
  | zero =>
    have hfil : E.filter (fun r => ∀ t ∈ (∅ : Finset Nat), r < t) = E :=
      Finset.filter_true_of_mem (fun r _ t ht => absurd ht (Finset.notMem_empty t))
    simp [hfil]
  -- One more round.
  | succ k ih =>
    -- Each term of the last round, opened once more by Buchstab's identity: the sets of k new
    -- wheels, sifted by the old wheels only, minus the sets of k + 1 new wheels.
    have key : ∑ T ∈ E.powersetCard k,
        weighted_survivors w (W ∪ E.filter (fun r => ∀ t ∈ T, r < t))
          (d * T.prod id) (N / T.prod id) =
        ∑ T ∈ E.powersetCard k, weighted_survivors w W (d * T.prod id) (N / T.prod id) -
          ∑ T ∈ E.powersetCard (k + 1),
            weighted_survivors w (W ∪ E.filter (fun r => ∀ t ∈ T, r < t))
              (d * T.prod id) (N / T.prod id) := by
      rw [← sum_powersetCard_succ E k (fun T => weighted_survivors w
        (W ∪ E.filter (fun r => ∀ t ∈ T, r < t)) (d * T.prod id) (N / T.prod id)),
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun T _ => ?_)
      beta_reduce
      -- The new wheels below every member of T are prime and none is an old wheel.
      have hEp : ∀ r ∈ E.filter (fun r => ∀ t ∈ T, r < t), r.Prime := fun r hr =>
        hE r (Finset.mem_filter.mp hr).1
      have hWEf : Disjoint W (E.filter (fun r => ∀ t ∈ T, r < t)) :=
        Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hWE
      rw [weighted_buchstab_holds M w W _ (d * T.prod id) (N / T.prod id) hW hEp hWEf]
      congr 1
      refine Finset.sum_congr rfl (fun q hq => ?_)
      have hq' := Finset.mem_filter.mp hq
      have hqT : q ∉ T := fun h => lt_irrefl q (hq'.2 q h)
      -- Below q and below all of T is below all of T with q added.
      have hfil : (E.filter (fun r => ∀ t ∈ T, r < t)).filter (fun r => r < q) =
          E.filter (fun r => ∀ t ∈ insert q T, r < t) := by
        ext r
        simp only [Finset.mem_filter, Finset.forall_mem_insert]
        tauto
      rw [hfil, Finset.prod_insert hqT, Nat.div_div_eq_div_mul, id_eq, mul_comm q (T.prod id),
        mul_assoc]
    -- Put the new round in place.
    rw [ih, Finset.sum_range_succ, key, zsmul_sub, pow_succ, mul_neg_one, neg_zsmul]
    abel

/-- **Routine.** With every weight 1, the weighted survivors are the survivor count, whatever the
factor. -/
private theorem weighted_survivors_one {M : Type} [AddCommMonoidWithOne M] (W : Finset Nat)
    (d N : Nat) :
    weighted_survivors (fun _ => (1 : M)) W d N = ((survivors_upto W N).card : M) := by
  simp [weighted_survivors]

/-- The claim `legendre_phi_recurrence`: the weighted recurrence with every weight 1. -/
theorem legendre_phi_recurrence_holds : legendre_phi_recurrence := by
  intro W q N hW hq hqW
  have h := weighted_legendre_recurrence_holds Nat (fun _ => 1) W q 1 N hW hq hqW
  simpa only [weighted_survivors_one, Nat.cast_id] using h

/-- The claim `buchstab_identity`: the weighted identity with every weight 1, as whole numbers. -/
theorem buchstab_identity_holds : buchstab_identity := by
  intro W E N hW hE hWE
  have h := weighted_buchstab_holds ℤ (fun _ => 1) W E 1 N hW hE hWE
  simpa only [weighted_survivors_one] using h

/-- The claim `buchstab_product_identity`: Mathlib's `Finset.prod_one_sub_ordered`. -/
theorem buchstab_product_identity_holds : buchstab_product_identity :=
  fun _ _ _ _ E x => Finset.prod_one_sub_ordered E x

#print axioms RNS.BuchstabIdentity.legendre_phi_recurrence_holds
#print axioms RNS.BuchstabIdentity.buchstab_identity_holds
#print axioms RNS.BuchstabIdentity.buchstab_product_identity_holds
#print axioms RNS.BuchstabIdentity.weighted_legendre_recurrence_holds
#print axioms RNS.BuchstabIdentity.weighted_legendre_holds
#print axioms RNS.BuchstabIdentity.weighted_buchstab_holds
#print axioms RNS.BuchstabIdentity.weighted_buchstab_iterate_holds

end RNS.BuchstabIdentity
