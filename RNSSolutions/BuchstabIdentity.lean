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

end RNS.BuchstabIdentity
