/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.BuchstabIdentity.Conclusions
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

The weighted claims (added 2026-12-27) repeat these steps with a weight on
every position and a fixed factor; the iterated form applies Buchstab's
identity round after round. All seven claims built clean on GitHub
(standard axioms only).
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

/-- The claim `legendre_phi_recurrence`. -/
theorem legendre_phi_recurrence_holds : legendre_phi_recurrence := by
  -- Take prime wheels W, a new prime q not in W, and N.
  intro W q N hW hq hqW
  -- q is positive.
  have hq0 : 0 < q := hq.pos
  -- The old survivors split into those q divides and those it does not.
  have hsplit : ((survivors_upto W N).filter (fun k => q ∣ k)).card +
      ((survivors_upto W N).filter (fun k => ¬ q ∣ k)).card = (survivors_upto W N).card :=
    Finset.card_filter_add_card_filter_not _
  -- Those q does not divide are the survivors of W with q added.
  have h1 : (survivors_upto W N).filter (fun k => ¬ q ∣ k) = survivors_upto (insert q W) N := by
    ext k
    simp only [survivors_upto, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
      forall_eq_or_imp]
    tauto
  -- Those q divides match one-for-one the old survivors up to N / q (divide by q / multiply by q):
  have h2 : ((survivors_upto W N).filter (fun k => q ∣ k)).card =
      (survivors_upto W (N / q)).card := by
    apply Finset.card_nbij' (fun k => k / q) (fun j => q * j)
    -- a multiple k = q j of q that survives W gives j:
    · intro k hk
      simp only [Finset.mem_coe, survivors_upto, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      obtain ⟨⟨⟨h1k, hkN⟩, hsurv⟩, hqk⟩ := hk
      obtain ⟨j, rfl⟩ := hqk
      rw [Nat.mul_div_cancel_left j hq0]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      -- j is at least 1,
      · rcases Nat.eq_zero_or_pos j with hj | hj
        · subst hj; simp at h1k
        · exact hj
      -- at most N / q,
      · exact (Nat.le_div_iff_mul_le hq0).mpr (by rw [mul_comm]; exact hkN)
      -- and survives W (a wheel dividing j would divide q j).
      · intro r hr hrj
        exact hsurv r hr (Dvd.dvd.mul_left hrj q)
    -- a survivor j up to N / q gives q j:
    · intro j hj
      simp only [Finset.mem_coe, survivors_upto, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
      obtain ⟨⟨hj1, hjN⟩, hsurv⟩ := hj
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, dvd_mul_right q j⟩
      -- q j is at least 1,
      · have := Nat.mul_pos hq0 hj1
        omega
      -- at most N,
      · have := (Nat.le_div_iff_mul_le hq0).mp hjN
        rw [mul_comm]; exact this
      -- and survives W: a wheel dividing q j divides q or j; it is not q (q is not in W), and it
      -- does not divide j.
      · intro r hr hrd
        rcases (Nat.Prime.dvd_mul (hW r hr)).mp hrd with h | h
        · have hrq : r = q := (Nat.prime_dvd_prime_iff_eq (hW r hr) hq).mp h
          subst hrq
          exact hqW hr
        · exact hsurv r hr h
    -- Multiplying and dividing undo each other, both ways.
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_filter] at hk
      show q * (k / q) = k
      exact Nat.mul_div_cancel' hk.2
    · intro j _
      show q * j / q = j
      exact Nat.mul_div_cancel_left j hq0
  -- Put the two parts together.
  rw [← h1, ← h2]
  omega

/-- The claim `buchstab_identity`. -/
theorem buchstab_identity_holds : buchstab_identity := by
  intro W E N hW hE hWE
  -- Add the new wheels one at a time, largest last.
  induction E using Finset.induction_on_max with
  -- No new wheels: nothing to subtract.
  | empty => simp
  -- Adding a new wheel a, larger than all of E so far.
  | insert a E hlt ih =>
    -- The rest of E is prime and disjoint from W;
    have hE' : ∀ r ∈ E, r.Prime := fun r hr => hE r (Finset.mem_insert_of_mem hr)
    have hWE' : Disjoint W E := Finset.disjoint_of_subset_right (Finset.subset_insert a E) hWE
    -- a is not in E or W, and is prime;
    have haE : a ∉ E := fun h => lt_irrefl a (hlt a h)
    have haW : a ∉ W := fun h => Finset.disjoint_left.mp hWE h (Finset.mem_insert_self a E)
    have ha : a.Prime := hE a (Finset.mem_insert_self a E)
    -- W ∪ E is all prime, and a is not in it.
    have hWEp : ∀ r ∈ W ∪ E, r.Prime := fun r hr =>
      (Finset.mem_union.mp hr).elim (hW r) (hE' r)
    have haWE : a ∉ W ∪ E := fun h => (Finset.mem_union.mp h).elim haW haE
    -- The recurrence for adding a to W ∪ E.
    have hrec := legendre_phi_recurrence_holds (W ∪ E) a N hWEp ha haWE
    have h3 : ((survivors_upto (insert a (W ∪ E)) N).card : ℤ) +
        ((survivors_upto (W ∪ E) (N / a)).card : ℤ) = ((survivors_upto (W ∪ E) N).card : ℤ) := by
      exact_mod_cast hrec
    -- For the old new wheels, adding a (the largest) does not change "the new wheels smaller than
    -- q".
    have hsum : ∑ q ∈ E, ((survivors_upto (W ∪ (insert a E).filter (fun r => r < q)) (N / q)).card : ℤ)
        = ∑ q ∈ E, ((survivors_upto (W ∪ E.filter (fun r => r < q)) (N / q)).card : ℤ) :=
      Finset.sum_congr rfl (fun q hq => by rw [filter_insert_lt hlt hq])
    -- The sum over E ∪ {a} is the old sum plus a's term, whose "smaller wheels" are all of E.
    rw [Finset.union_insert, Finset.sum_insert haE, filter_insert_max hlt, hsum]
    -- Use the induction hypothesis for E.
    have ih' := ih hE' hWE'
    linarith

/-- The claim `buchstab_product_identity`: the same bookkeeping with shares. -/
theorem buchstab_product_identity_holds : buchstab_product_identity := by
  intro E x
  -- Add the members one at a time, largest last.
  induction E using Finset.induction_on_max with
  -- Empty: 1 = 1 − 0.
  | empty => simp
  -- Adding a, larger than everything in E.
  | insert a E hlt ih =>
    have haE : a ∉ E := fun h => lt_irrefl a (hlt a h)
    -- For the old members, adding a does not change "the members smaller than q".
    have hsum : ∑ q ∈ E, x q * ∏ r ∈ (insert a E).filter (fun r => r < q), (1 - x r)
        = ∑ q ∈ E, x q * ∏ r ∈ E.filter (fun r => r < q), (1 - x r) :=
      Finset.sum_congr rfl (fun q hq => by rw [filter_insert_lt hlt hq])
    -- Split off a's factor and a's term (whose "smaller" set is all of E).
    rw [Finset.prod_insert haE, Finset.sum_insert haE, filter_insert_max hlt, hsum]
    -- By induction, the old sum is 1 − (old product).
    have hs : ∑ q ∈ E, x q * ∏ r ∈ E.filter (fun r => r < q), (1 - x r) =
        1 - ∏ q ∈ E, (1 - x q) := by linarith
    -- Then the algebra closes.
    rw [hs]
    ring

#print axioms RNS.BuchstabIdentity.legendre_phi_recurrence_holds
#print axioms RNS.BuchstabIdentity.buchstab_identity_holds
#print axioms RNS.BuchstabIdentity.buchstab_product_identity_holds

/-! ## Weights, a fixed factor, and the iterated form (added 2026-12-27)

The weighted recurrence is the same split as `legendre_phi_recurrence_holds`,
with each survivor carrying its weight instead of counting 1. Legendre's
identity follows by adding the wheels one at a time. Buchstab's identity
follows as before, adding the new wheels largest last. The iterated form
applies Buchstab's identity to every term of the last round, and regroups the
results: a set of `k` new wheels together with a further new wheel below all
of them is the same thing as a set of `k + 1` new wheels, listed by its
smallest member.
-/

/-- The claim `weighted_legendre_recurrence`. -/
theorem weighted_legendre_recurrence_holds : weighted_legendre_recurrence := by
  intro M _ w W q d N hW hq hqW
  have hq0 : 0 < q := hq.pos
  -- The old survivors that q does not divide are the survivors of W with q added.
  have h1 : (survivors_upto W N).filter (fun k => ¬ q ∣ k) = survivors_upto (insert q W) N := by
    ext k
    simp only [survivors_upto, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
      forall_eq_or_imp]
    tauto
  -- The old survivors that q divides are q times the old survivors up to N / q, with the same
  -- weights once the factor q is moved into d.
  have h2 : ∑ k ∈ (survivors_upto W N).filter (fun k => q ∣ k), w (d * k) =
      ∑ j ∈ survivors_upto W (N / q), w (d * q * j) := by
    apply Finset.sum_nbij' (fun k => k / q) (fun j => q * j)
    -- a multiple k = q j of q that survives W gives j:
    · intro k hk
      simp only [survivors_upto, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      obtain ⟨⟨⟨h1k, hkN⟩, hsurv⟩, hqk⟩ := hk
      obtain ⟨j, rfl⟩ := hqk
      rw [Nat.mul_div_cancel_left j hq0]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rcases Nat.eq_zero_or_pos j with hj | hj
        · subst hj; simp at h1k
        · exact hj
      · exact (Nat.le_div_iff_mul_le hq0).mpr (by rw [mul_comm]; exact hkN)
      · intro r hr hrj
        exact hsurv r hr (Dvd.dvd.mul_left hrj q)
    -- a survivor j up to N / q gives q j:
    · intro j hj
      simp only [survivors_upto, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
      obtain ⟨⟨hj1, hjN⟩, hsurv⟩ := hj
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, dvd_mul_right q j⟩
      · have := Nat.mul_pos hq0 hj1
        omega
      · have := (Nat.le_div_iff_mul_le hq0).mp hjN
        rw [mul_comm]; exact this
      · intro r hr hrd
        rcases (Nat.Prime.dvd_mul (hW r hr)).mp hrd with h | h
        · have hrq : r = q := (Nat.prime_dvd_prime_iff_eq (hW r hr) hq).mp h
          subst hrq
          exact hqW hr
        · exact hsurv r hr h
    -- multiplying and dividing undo each other, both ways;
    · intro k hk
      simp only [Finset.mem_filter] at hk
      exact Nat.mul_div_cancel' hk.2
    · intro j _
      exact Nat.mul_div_cancel_left j hq0
    -- and the weights agree: d times q j is d q times j.
    · intro k hk
      simp only [Finset.mem_filter] at hk
      obtain ⟨j, rfl⟩ := hk.2
      rw [Nat.mul_div_cancel_left j hq0, mul_assoc]
  -- Put the two parts together.
  unfold weighted_survivors
  rw [← h1, ← h2]
  exact (add_comm _ _).trans (Finset.sum_filter_add_sum_filter_not _ _ _)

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

#print axioms RNS.BuchstabIdentity.weighted_legendre_recurrence_holds
#print axioms RNS.BuchstabIdentity.weighted_legendre_holds
#print axioms RNS.BuchstabIdentity.weighted_buchstab_holds
#print axioms RNS.BuchstabIdentity.weighted_buchstab_iterate_holds

end RNS.BuchstabIdentity
