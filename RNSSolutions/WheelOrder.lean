/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List -- `List.prod_pos`
import Mathlib.Tactic.Push                                    -- `push Not`
import RNSNetwork.Nodes.WheelOrder.Conclusions

/-!
# Proofs for WheelOrder

Rests on no other node. Tactic proofs are copied from `rns_sieve_6.lean`,
Parts F and G; the only changes are an `unfold` of each stated claim, and
private helpers.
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

/-- The number of positions in one cycle of the wheels in `l` that no wheel of `l` divides. -/
private def avoid_count (l : List Nat) : Nat :=
  ((Finset.range l.prod).filter (fun x => ∀ q ∈ l, ¬ q ∣ x)).card

/-- **Routine.** If s divides R, then s divides k exactly when it divides the remainder of k on R. -/
private theorem dvd_mod_iff_dvd (s R k : Nat) (hsR : s ∣ R) : s ∣ (k % R) ↔ s ∣ k := by
  -- k = R × (k / R) + (k mod R),
  have hdm : R * (k / R) + k % R = k := Nat.div_add_mod k R
  -- and s divides R × (k / R).
  have hsdvd : s ∣ (R * (k / R)) := hsR.mul_right (k / R)
  constructor
  -- If s divides the remainder, it divides the sum.
  · intro h
    have hsum : s ∣ (R * (k / R) + k % R) := Nat.dvd_add hsdvd h
    rwa [hdm] at hsum
  -- If s divides k, it divides the remainder (the difference).
  · intro h
    rw [← hdm] at h
    exact (Nat.dvd_add_right hsdvd).mp h

/-- **Routine.** Every member of a list divides its product. -/
private theorem mem_dvd_prod (l : List Nat) (q : Nat) (hq : q ∈ l) : q ∣ l.prod := by
  -- Build up the list.
  induction l with
  | nil => cases hq
  | cons a t ih =>
    -- The head divides the product directly; a later member divides the tail's product.
    rw [List.prod_cons]
    rcases List.mem_cons.mp hq with rfl | hqt
    · exact Dvd.dvd.mul_right (dvd_refl q) t.prod
    · exact (ih hqt).mul_left a

/-- **Key.** The open positions of a cycle of distinct prime wheels number the product of (wheel −
1). -/
private theorem avoid_count_eq_prod (l : List Nat) (hl : ∀ q ∈ l, q.Prime) (hnd : l.Nodup) :
    avoid_count l = (l.map (· - 1)).prod := by
  -- Add the wheels to the list one at a time.
  induction l with
  -- No wheels: the cycle is 1, with one open position.
  | nil => simp [avoid_count]
  -- Adding a wheel q to the front of the list `rest`.
  | cons q rest ih =>
    have hq_prime : q.Prime := hl q List.mem_cons_self
    have hrest_prime : ∀ s ∈ rest, s.Prime := fun s hs => hl s (List.mem_cons_of_mem q hs)
    have hqnr : q ∉ rest := (List.nodup_cons.mp hnd).1
    have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd).2
    -- By induction, the rest leave the product of (s − 1) open.
    have ih' : avoid_count rest = (rest.map (· - 1)).prod := ih hrest_prime hnd_rest
    -- Let R be the product of the rest; it is positive.
    set R := rest.prod with hRdef
    have hRpos : 0 < R := by
      rw [hRdef]
      exact List.prod_pos (fun s hs => (hrest_prime s hs).pos)
    -- Let S be the open positions of the rest in one cycle of length R.
    set S : Finset Nat := (Finset.range R).filter (fun j => ∀ s ∈ rest, ¬ s ∣ j) with hSdef
    have hScard : S.card = avoid_count rest := by
      rw [hSdef, hRdef]
      rfl
    -- All of them are below R.
    have hSlt : ∀ r ∈ S, r < R := by
      intro r hr
      rw [hSdef, Finset.mem_filter, Finset.mem_range] at hr
      exact hr.1
    -- Copying the cycle R q times: the positions open for the rest number |S| × q.
    have hblock := card_filter_mod_mul R q hRpos S hSlt
    rw [hScard] at hblock
    -- (Being open for the rest only depends on the position within R.)
    have hpred_eq : (Finset.range (R * q)).filter (fun k => k % R ∈ S)
        = (Finset.range (R * q)).filter (fun k => ∀ s ∈ rest, ¬ s ∣ k) := by
      apply Finset.filter_congr
      intro k _
      rw [hSdef, Finset.mem_filter, Finset.mem_range]
      constructor
      · intro h s hs hsdvd
        have hsR : s ∣ R := hRdef ▸ mem_dvd_prod rest s hs
        exact h.2 s hs ((dvd_mod_iff_dvd s R k hsR).mpr hsdvd)
      · intro h
        refine ⟨Nat.mod_lt k hRpos, ?_⟩
        intro s hs hsdvd
        have hsR : s ∣ R := hRdef ▸ mem_dvd_prod rest s hs
        exact h s hs ((dvd_mod_iff_dvd s R k hsR).mp hsdvd)
    rw [hpred_eq] at hblock
    -- So the positions below q R open for the rest number (open for rest) × q.
    have hT1 : ((Finset.range (q * R)).filter (fun k => ∀ s ∈ rest, ¬ s ∣ k)).card
        = avoid_count rest * q := by
      rw [Nat.mul_comm q R]
      exact hblock
    -- Of those, the multiples of q number (open for rest) (step above).
    have hmult : ((Finset.range (q * R)).filter (fun k => q ∣ k ∧ ∀ s ∈ rest, ¬ s ∣ k)).card
        = avoid_count rest := by
      rw [card_multiples_avoid q R hq_prime rest hrest_prime hqnr]
      exact hScard
    -- Split the positions open for the rest into multiples of q and the others.
    have hsplit : (Finset.range (q * R)).filter (fun k => ∀ s ∈ rest, ¬ s ∣ k)
        = ((Finset.range (q * R)).filter (fun k => q ∣ k ∧ ∀ s ∈ rest, ¬ s ∣ k))
          ∪ ((Finset.range (q * R)).filter (fun k => ¬ q ∣ k ∧ ∀ s ∈ rest, ¬ s ∣ k)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range]
      constructor
      · rintro ⟨hklt, havoid⟩
        by_cases hqk : q ∣ k
        · exact Or.inl ⟨hklt, hqk, havoid⟩
        · exact Or.inr ⟨hklt, hqk, havoid⟩
      · rintro (⟨hklt, _, havoid⟩ | ⟨hklt, _, havoid⟩) <;> exact ⟨hklt, havoid⟩
    -- The two parts are disjoint.
    have hdisjoint : Disjoint
        ((Finset.range (q * R)).filter (fun k => q ∣ k ∧ ∀ s ∈ rest, ¬ s ∣ k))
        ((Finset.range (q * R)).filter (fun k => ¬ q ∣ k ∧ ∀ s ∈ rest, ¬ s ∣ k)) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_filter] at ha hb
      exact hb.2.1 ha.2.1
    -- So the counts add.
    have hcardsum : ((Finset.range (q * R)).filter (fun k => ∀ s ∈ rest, ¬ s ∣ k)).card
        = ((Finset.range (q * R)).filter (fun k => q ∣ k ∧ ∀ s ∈ rest, ¬ s ∣ k)).card
          + ((Finset.range (q * R)).filter (fun k => ¬ q ∣ k ∧ ∀ s ∈ rest, ¬ s ∣ k)).card := by
      rw [hsplit]
      exact Finset.card_union_of_disjoint hdisjoint
    -- The non-multiples of q that are open for the rest are exactly the positions open for all of q
    -- :: rest.
    have hfinal_set_eq : (Finset.range (q * R)).filter (fun k => ¬ q ∣ k ∧ ∀ s ∈ rest, ¬ s ∣ k)
        = (Finset.range ((q :: rest).prod)).filter (fun k => ∀ t ∈ (q :: rest), ¬ t ∣ k) := by
      have hprodeq : (q :: rest).prod = q * R := by
        rw [List.prod_cons, hRdef]
      rw [hprodeq]
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, List.mem_cons]
      constructor
      · rintro ⟨hklt, hqk, havoid⟩
        refine ⟨hklt, ?_⟩
        intro t ht
        rcases ht with rfl | htrest
        · exact hqk
        · exact havoid t htrest
      · intro ⟨hklt, havoid⟩
        refine ⟨hklt, havoid q (Or.inl rfl), ?_⟩
        intro s hs
        exact havoid s (Or.inr hs)
    -- So the new open count is (open for rest) × q − (open for rest) = (open for rest) × (q − 1).
    have hqcount : avoid_count (q :: rest)
        = ((Finset.range (q * R)).filter (fun k => ¬ q ∣ k ∧ ∀ s ∈ rest, ¬ s ∣ k)).card := by
      unfold avoid_count
      rw [hfinal_set_eq]
    -- Write q = q′ + 1.
    obtain ⟨q', hq'⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by have := hq_prime.two_le; omega⟩
    have hXeq : ((Finset.range (q * R)).filter (fun k => ¬ q ∣ k ∧ ∀ s ∈ rest, ¬ s ∣ k)).card
        = avoid_count rest * q' := by
      have hd : avoid_count rest * q = avoid_count rest * q' + avoid_count rest := by
        rw [hq']; ring
      omega
    rw [hqcount, hXeq]
    -- And the product of (wheel − 1) gains the factor q − 1 = q′.
    have hmap : (q :: rest).map (· - 1) = q' :: rest.map (· - 1) := by
      simp [hq']
    rw [hmap, List.prod_cons, ← ih']
    ring

/-- The number of positions in the full cycle that the wheel p blocks for the first time (no earlier
wheel divides them). -/
private def new_wheel_count (before : List Nat) (p : Nat) (after : List Nat) : Nat :=
  ((Finset.range ((before ++ p :: after).prod)).filter
    (fun x => p ∣ x ∧ ∀ q ∈ before, ¬ q ∣ x)).card

/-- **Step.** The first-time blocks of p are (earlier open positions) × (later sizes). -/
private theorem wheel_marginal_new_formula_aux (before : List Nat) (p : Nat)
    (after : List Nat) (hp : p.Prime) (hbefore_prime : ∀ q ∈ before, q.Prime)
    (hbefore_nodup : before.Nodup) (hp_notin_before : p ∉ before) :
    new_wheel_count before p after = (before.map (· - 1)).prod * after.prod := by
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
      refine ⟨(dvd_mod_iff_dvd p M k hpM).mp h.2.1, ?_⟩
      intro q hq hqdvd
      have hqM : q ∣ M := by
        rw [hMdef]; exact Dvd.dvd.mul_right (mem_dvd_prod before q hq) p
      exact h.2.2 q hq ((dvd_mod_iff_dvd q M k hqM).mpr hqdvd)
    · intro h
      refine ⟨Nat.mod_lt k hMpos, (dvd_mod_iff_dvd p M k hpM).mpr h.1, ?_⟩
      intro q hq hqdvd
      have hqM : q ∣ M := by
        rw [hMdef]; exact Dvd.dvd.mul_right (mem_dvd_prod before q hq) p
      exact h.2 q hq ((dvd_mod_iff_dvd q M k hqM).mp hqdvd)
  rw [hpred_eq] at hblock
  -- Within one cycle M = p × Mb, the first-time blocks of p are p times the open positions of the
  -- earlier wheels,
  have hS'card : S'.card = (before.map (· - 1)).prod := by
    have h := card_multiples_avoid p Mb hp before hbefore_prime hp_notin_before
    have hMeq : M = p * Mb := by rw [hMdef]; ring
    have hrhs : ((Finset.range Mb).filter (fun j => ∀ q ∈ before, ¬ q ∣ j)).card
        = avoid_count before := by
      unfold avoid_count
      rw [hMbdef]
    rw [hS'def, hMeq, h, hrhs]
    -- which number the product of (wheel − 1) over the earlier wheels.
    exact avoid_count_eq_prod before hbefore_prime hbefore_nodup
  unfold new_wheel_count
  rw [hprod_eq, hblock, hS'card]

/-- The claim `wheel_marginal_new_formula`: it is exactly the step above. -/
theorem wheel_marginal_new_formula_holds : wheel_marginal_new_formula := by
  unfold wheel_marginal_new_formula
  intro before p after hp hbefore_prime hbefore_nodup hp_notin_before
  exact wheel_marginal_new_formula_aux before p after hp hbefore_prime hbefore_nodup
    hp_notin_before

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
