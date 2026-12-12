/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.ResidueReduction.Conclusions
import Mathlib.Tactic

/-!
# Proofs for ResidueReduction

Built clean by `lake build RNSSolutions` on 2026-11-23; `#print axioms` shows only
`propext`, `Classical.choice`, `Quot.sound`.

Suppose a counterexample has no speed divisible by the wheel. Its remainders
for the modulus are none of them multiples of the wheel (the wheel divides the
modulus). Leaving out one speed, any common factor of the rest and the modulus
divides those speeds; if it also divided the left-out speed it would divide
all, so it is 1; otherwise `TeamShift` (with the conjecture for one runner
fewer) makes the whole set lonely. So the remainders pass the check's
conditions, the check gives a time, and since only remainders matter
(`far_mod`), that time is lonely for the speeds themselves.
-/

namespace RNS.ResidueReduction

open RNS.PileUpLock

/-- **Routine.** Two positions with the same remainder are equally far from the start. -/
theorem far_congr (n m : ℕ) (y y' : ℤ) (h : y % (m : ℤ) = y' % (m : ℤ)) :
    far n m y ↔ far n m y' := by
  unfold far
  rw [h]

/-- The claim `far_mod`. -/
theorem far_mod_holds : far_mod := by
  intro n m y
  -- A remainder has the same remainder as the original.
  exact far_congr n m _ _ (Int.emod_emod y m)

/-- A number is its remainder plus a multiple of the modulus, so anything
dividing the modulus and the remainder divides the number. -/
theorem dvd_of_dvd_emod {d y m : ℤ} (hm : d ∣ m) (hr : d ∣ y % m) : d ∣ y := by
  have h := Int.emod_add_ediv_mul y m
  rw [← h]
  exact dvd_add hr (dvd_mul_of_dvd_right hm _)

/-- The claim `residue_check_forces_divisor`, from TeamShift. Roadmap: suppose no speed is divisible
by p; reduce every speed modulo M = (k + 1)p; the remainders pass the two conditions of the
residue check; the check gives a time at which every remainder is far, and so every speed is
far, contradicting that the set is never lonely. -/
theorem residue_check_forces_divisor_step (hTS : RNS.TeamShift.team_shift) :
    residue_check_forces_divisor := by
  -- Take k ≥ 3 runners, the wheel p, and a never-lonely set S of k speeds with no common factor.
  intro k p hk hp hLR hcheck S hcard h0 hgcd hS
  -- Suppose no speed in S is divisible by p.
  by_contra hnone
  have hnd : ∀ v ∈ S, ¬ (p : ℤ) ∣ v := fun v hv h => hnone ⟨v, hv, h⟩
  -- The modulus M = (k + 1)p is positive and divisible by p.
  set Mn : ℕ := (k + 1) * p with hMn
  have hMpos : 0 < Mn := Nat.mul_pos (by omega) hp
  have hM : (0 : ℤ) < (Mn : ℤ) := by exact_mod_cast hMpos
  have hpM : (p : ℤ) ∣ (Mn : ℤ) := ⟨(k + 1 : ℕ), by rw [hMn]; push_cast; ring⟩
  -- The remainders of the speeds modulo M, as a multiset of size k.
  set f : ℤ → ℤ := fun v => v % (Mn : ℤ) with hf
  set R : Multiset ℤ := S.val.map f with hR
  have hRcard : Multiset.card R = k := by
    rw [hR, Multiset.card_map]
    exact hcard
  -- the remainders meet the size and wheel conditions
  have hRent : ∀ r ∈ R, 0 ≤ r ∧ r < (Mn : ℤ) ∧ ¬ (p : ℤ) ∣ r := by
    intro r hr
    obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp hr
    -- Each remainder lies in 0 … M − 1, and is not divisible by p (otherwise its speed would be).
    refine ⟨Int.emod_nonneg v (ne_of_gt hM), Int.emod_lt_of_pos v hM, ?_⟩
    intro hpr
    exact hnd v (Finset.mem_val.mp hv) (dvd_of_dvd_emod hpM (show (p : ℤ) ∣ v % (Mn : ℤ) from hpr))
  -- leaving out one speed, the rest share no factor with the modulus
  have hRgcd : ∀ r ∈ R, Int.gcd (R.erase r).gcd (Mn : ℤ) = 1 := by
    -- Fix the speed u left out.
    intro r hr
    obtain ⟨u, hu', rfl⟩ := Multiset.mem_map.mp hr
    have hu : u ∈ S := Finset.mem_val.mp hu'
    -- The other remainders are the remainders of S without u.
    have herase : R.erase (f u) = (S.erase u).val.map f := by
      rw [hR, Finset.erase_val, Multiset.map_erase_of_mem f S.val hu']
    -- Let q be the common factor of those remainders with M.
    set q : ℤ := (Int.gcd (R.erase (f u)).gcd (Mn : ℤ) : ℤ) with hq
    have hqA : q ∣ (R.erase (f u)).gcd := Int.gcd_dvd_left _ _
    have hqM : q ∣ (Mn : ℤ) := Int.gcd_dvd_right _ _
    -- q divides every other speed (a remainder plus a multiple of M).
    have hqT : ∀ v ∈ S.erase u, q ∣ v := by
      intro v hv
      have hmem : f v ∈ R.erase (f u) := by
        rw [herase]
        exact Multiset.mem_map_of_mem f (Finset.mem_val.mpr hv)
      exact dvd_of_dvd_emod hqM (show q ∣ v % (Mn : ℤ) from dvd_trans hqA (Multiset.gcd_dvd hmem))
    -- Two cases on whether q also divides u.
    by_cases hqu : q ∣ u
    -- If it does, q divides every speed, so q divides their gcd 1, and q = 1.
    · have hall : ∀ v ∈ S, q ∣ id v := by
        intro v hv
        by_cases hvu : v = u
        · rw [hvu]; exact hqu
        · exact hqT v (Finset.mem_erase.mpr ⟨hvu, hv⟩)
      have h1 : q ∣ 1 := by
        rw [← hgcd]
        exact Finset.dvd_gcd hall
      have hq1 : q = 1 := Int.eq_one_of_dvd_one (by rw [hq]; positivity) h1
      rw [hq] at hq1
      exact_mod_cast hq1
    -- If not, the k − 1 other speeds have a lonely time (the conjecture for one runner fewer),
    · exfalso
      apply hS
      have hTcard : (S.erase u).card = k - 1 := by
        rw [Finset.card_erase_of_mem hu, hcard]
      have hT0 : 0 ∉ S.erase u := fun h => h0 (Finset.mem_of_mem_erase h)
      have hTlonely : has_lonely_time (S.erase u) := hLR (S.erase u) hT0 (by omega)
      -- and TeamShift adds u back while keeping a lonely time (q divides the others but not u).
      -- That contradicts S never being lonely.
      have := hTS (S.erase u) u q (by omega) (Finset.notMem_erase u S) hqT hqu hTlonely
      rwa [Finset.insert_erase hu] at this
  -- the check gives a time, and only remainders matter
  -- The residue check gives a time t at which every remainder is far,
  obtain ⟨t, ht⟩ := hcheck R hRcard hRent hRgcd
  apply hS
  -- so the time t/M works for S too: the speed times t has the same remainder as the remainder
  -- times t.
  refine ⟨Mn, t, hMpos, fun v hv => ?_⟩
  have hfar := ht (f v) (Multiset.mem_map_of_mem f (Finset.mem_val.mpr hv))
  rw [hcard]
  have hy : (f v * t) % (Mn : ℤ) = (v * t) % (Mn : ℤ) := by
    show (v % (Mn : ℤ) * t) % (Mn : ℤ) = (v * t) % (Mn : ℤ)
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  exact (far_congr (k + 1) Mn _ _ hy).mp hfar

end RNS.ResidueReduction

#print axioms RNS.ResidueReduction.far_mod_holds
#print axioms RNS.ResidueReduction.residue_check_forces_divisor_step


/-! ## The small-field checks

`small_field_checks` is proved by a finite pass the kernel evaluates
(`decide +kernel`, no extra axiom). `tupleOK k p l` is the residue check's
condition for one list `l` of remainders, as a yes/no value: either `l` breaks
one of the two hypotheses, or some time with the modulus as denominator puts
every runner far from the start. Only the multiset of remainders matters, so
`allSorted` runs through the lists in increasing order only (each multiset
once), and `firstFrom` splits the first (smallest) entry into blocks so that
no single kernel check is large. The soundness lemma `residue_check_of_blocks`
turns a passing pass into `residue_check`: every multiset of remainders is the
multiset of its sorted list, and every sorted list with entries below the
modulus is visited.
-/

namespace RNS.ResidueReduction

open RNS.PileUpLock

instance instDecidableFar (n m : ℕ) (y : ℤ) : Decidable (far n m y) :=
  inferInstanceAs (Decidable ((m : ℤ) ≤ (n : ℤ) * (y % (m : ℤ)) ∧
    (m : ℤ) ≤ (n : ℤ) * ((m : ℤ) - y % (m : ℤ))))

/-- The residue check's condition for one list of remainders, as a yes/no value. -/
def tupleOK (k p : ℕ) (l : List ℤ) : Bool :=
  !(l.all fun r => decide (0 ≤ r ∧ r < (((k + 1) * p : ℕ) : ℤ) ∧ ¬ (p : ℤ) ∣ r)) ||
  !(l.all fun r => decide (Int.gcd ((l : Multiset ℤ).erase r).gcd (((k + 1) * p : ℕ) : ℤ) = 1)) ||
  (List.range ((k + 1) * p)).any
    (fun t => l.all fun r => decide (far (k + 1) ((k + 1) * p) (r * (t : ℤ))))

/-- **Routine.**

Every increasing list of `j` entries from `lo` up to below `m`, handed to `P`. -/
def allSorted (m : ℕ) : ℕ → ℤ → (List ℤ → Bool) → Bool
  | 0, _, P => P []
  | j + 1, lo, P => (List.range m).all fun a =>
      !decide (lo ≤ (a : ℤ)) || allSorted m j (a : ℤ) (fun rest => P ((a : ℤ) :: rest))

/-- **Routine.**

The first entry running from `lo` through `lo + c - 1`, the rest increasing from it. -/
def firstFrom (m j : ℕ) (P : List ℤ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, c + 1 => allSorted m j (lo : ℤ) (fun rest => P ((lo : ℤ) :: rest)) &&
      firstFrom m j P (lo + 1) c

/-- **Routine.** If `allSorted` passes, then `P` holds for every increasing list of the right length
with entries from `lo` up to below `m`. -/
theorem allSorted_spec (m : ℕ) :
    ∀ (j : ℕ) (lo : ℤ) (P : List ℤ → Bool), allSorted m j lo P = true →
      ∀ l : List ℤ, l.length = j → l.Pairwise (· ≤ ·) →
        (∀ x ∈ l, lo ≤ x ∧ 0 ≤ x ∧ x < (m : ℤ)) → P l = true := by
  intro j
  -- Induction on the length.
  induction j with
  -- Length 0: only the empty list.
  | zero =>
    intro lo P h l hl _ _
    cases l with
    | nil => simpa [allSorted] using h
    | cons b l' => simp at hl
  -- Length j + 1: the first entry x is a whole number a below m,
  | succ j ih =>
    intro lo P h l hl hs hb
    cases l with
    | nil => simp at hl
    | cons x l' =>
      have hx := hb x (by simp)
      obtain ⟨a, rfl⟩ : ∃ a : ℕ, x = (a : ℤ) := ⟨x.toNat, (Int.toNat_of_nonneg hx.2.1).symm⟩
      have ha : a ∈ List.range m := List.mem_range.mpr (by omega)
      simp only [allSorted] at h
      -- `allSorted` checked it (x ≥ lo),
      have h1 := List.all_eq_true.mp h a ha
      have key : ∀ u v : Bool, (!u || v) = true → u = true → v = true := by decide
      have h2 := key _ _ h1 (decide_eq_true hx.1)
      rw [List.pairwise_cons] at hs
      -- and the rest is increasing from x.
      exact ih (a : ℤ) (fun rest => P ((a : ℤ) :: rest)) h2 l' (by simpa using hl) hs.2
        (fun y hy => ⟨hs.1 y hy, (hb y (List.mem_cons_of_mem _ hy)).2⟩)

/-- **Routine.** If `firstFrom` passes on a block, then `allSorted` passes for each first entry in
the block. -/
theorem firstFrom_spec (m j : ℕ) (P : List ℤ → Bool) :
    ∀ (c lo : ℕ), firstFrom m j P lo c = true →
      ∀ a, lo ≤ a → a < lo + c →
        allSorted m j (a : ℤ) (fun rest => P ((a : ℤ) :: rest)) = true := by
  intro c
  induction c with
  | zero => intro lo _ a h1 h2; omega
  | succ c ih =>
    intro lo h a h1 h2
    simp only [firstFrom, Bool.and_eq_true] at h
    by_cases hal : a = lo
    · subst hal; exact h.1
    · exact ih (lo + 1) h.2 a (by omega) (by omega)

/-- **Routine.** Two adjacent passing blocks join into one passing block. -/
theorem firstFrom_append (m j : ℕ) (P : List ℤ → Bool) :
    ∀ (c1 lo c2 : ℕ), firstFrom m j P lo c1 = true →
      firstFrom m j P (lo + c1) c2 = true → firstFrom m j P lo (c1 + c2) = true := by
  intro c1
  induction c1 with
  | zero => intro lo c2 _ h2; simpa using h2
  | succ c1 ih =>
    intro lo c2 h1 h2
    rw [show c1 + 1 + c2 = (c1 + c2) + 1 by omega]
    simp only [firstFrom, Bool.and_eq_true] at h1 ⊢
    refine ⟨h1.1, ih (lo + 1) c2 h1.2 ?_⟩
    rw [show lo + 1 + c1 = lo + (c1 + 1) by omega]
    exact h2

/-- **Soundness.** If every increasing list of remainders passes `tupleOK`,
the residue check holds. -/
theorem residue_check_of_blocks (j p : ℕ)
    (h : firstFrom ((j + 1 + 1) * p) j (tupleOK (j + 1) p) 0 ((j + 1 + 1) * p) = true) :
    residue_check (j + 1) p := by
  -- Take a multiset of remainders meeting the two conditions.
  intro R hcard hR hg
  -- Write it as a sorted list.
  obtain ⟨l, hls, rfl⟩ : ∃ l : List ℤ, l.Pairwise (· ≤ ·) ∧ (l : Multiset ℤ) = R :=
    ⟨R.sort (· ≤ ·), Multiset.pairwise_sort R _, Multiset.sort_eq R _⟩
  have hl : l.length = j + 1 := by simpa using hcard
  have hb : ∀ x ∈ l, (0 : ℤ) ≤ x ∧ 0 ≤ x ∧ x < ((((j + 1 + 1) * p : ℕ) : ℤ)) := by
    intro x hx
    have := hR x (Multiset.mem_coe.mpr hx)
    exact ⟨this.1, this.1, this.2.1⟩
  -- The pass covers every first entry, so `allSorted` passes from 0,
  have hall : allSorted ((j + 1 + 1) * p) (j + 1) 0 (tupleOK (j + 1) p) = true := by
    simp only [allSorted]
    refine List.all_eq_true.mpr (fun a ha => ?_)
    have hx := firstFrom_spec _ j _ _ 0 h a (Nat.zero_le a)
      (by simpa using List.mem_range.mp ha)
    simp [hx]
  -- and so the sorted list passes `tupleOK`.
  have ht := allSorted_spec _ (j + 1) 0 _ hall l hl hls hb
  unfold tupleOK at ht
  -- It meets the size and wheel condition,
  have h1 : (l.all fun r => decide (0 ≤ r ∧ r < ((((j + 1 + 1) * p : ℕ) : ℤ)) ∧
      ¬ (p : ℤ) ∣ r)) = true :=
    List.all_eq_true.mpr (fun r hr => decide_eq_true (hR r (Multiset.mem_coe.mpr hr)))
  -- and the common-factor condition,
  have h2 : (l.all fun r => decide (Int.gcd ((l : Multiset ℤ).erase r).gcd
      ((((j + 1 + 1) * p : ℕ) : ℤ)) = 1)) = true :=
    List.all_eq_true.mpr (fun r hr => decide_eq_true (hg r (Multiset.mem_coe.mpr hr)))
  -- so the third alternative holds: some time puts every runner far.
  have key : ∀ (x y z : Bool), (!x || !y || z) = true → x = true → y = true → z = true := by
    decide
  have hz := key _ _ _ ht h1 h2
  obtain ⟨t, -, htt⟩ := List.any_eq_true.mp hz
  exact ⟨(t : ℤ), fun r hr =>
    of_decide_eq_true (List.all_eq_true.mp htt r (Multiset.mem_coe.mp hr))⟩

/-- **Routine.** One block of the kernel pass (each block is checked by the Lean kernel separately
so that no single check is too large). -/
private theorem block_3_2_0 :
    firstFrom ((2 + 1 + 1) * 2) 2 (tupleOK (2 + 1) 2) 0 8 = true := by
  decide +kernel

theorem residue_check_3_2 : residue_check (2 + 1) 2 :=
  residue_check_of_blocks 2 2 block_3_2_0

private theorem block_3_3_0 :
    firstFrom ((2 + 1 + 1) * 3) 2 (tupleOK (2 + 1) 3) 0 12 = true := by
  decide +kernel

theorem residue_check_3_3 : residue_check (2 + 1) 3 :=
  residue_check_of_blocks 2 3 block_3_3_0

private theorem block_3_7_0 :
    firstFrom ((2 + 1 + 1) * 7) 2 (tupleOK (2 + 1) 7) 0 7 = true := by
  decide +kernel

private theorem block_3_7_1 :
    firstFrom ((2 + 1 + 1) * 7) 2 (tupleOK (2 + 1) 7) 7 7 = true := by
  decide +kernel

private theorem block_3_7_2 :
    firstFrom ((2 + 1 + 1) * 7) 2 (tupleOK (2 + 1) 7) 14 7 = true := by
  decide +kernel

private theorem block_3_7_3 :
    firstFrom ((2 + 1 + 1) * 7) 2 (tupleOK (2 + 1) 7) 21 7 = true := by
  decide +kernel

theorem residue_check_3_7 : residue_check (2 + 1) 7 :=
  residue_check_of_blocks 2 7 (firstFrom_append _ _ _ 21 0 7 (firstFrom_append _ _ _ 14 0 7 (firstFrom_append _ _ _ 7 0 7 block_3_7_0 block_3_7_1) block_3_7_2) block_3_7_3)

private theorem block_3_11_0 :
    firstFrom ((2 + 1 + 1) * 11) 2 (tupleOK (2 + 1) 11) 0 4 = true := by
  decide +kernel

private theorem block_3_11_1 :
    firstFrom ((2 + 1 + 1) * 11) 2 (tupleOK (2 + 1) 11) 4 4 = true := by
  decide +kernel

private theorem block_3_11_2 :
    firstFrom ((2 + 1 + 1) * 11) 2 (tupleOK (2 + 1) 11) 8 4 = true := by
  decide +kernel

private theorem block_3_11_3 :
    firstFrom ((2 + 1 + 1) * 11) 2 (tupleOK (2 + 1) 11) 12 4 = true := by
  decide +kernel

private theorem block_3_11_4 :
    firstFrom ((2 + 1 + 1) * 11) 2 (tupleOK (2 + 1) 11) 16 4 = true := by
  decide +kernel

private theorem block_3_11_5 :
    firstFrom ((2 + 1 + 1) * 11) 2 (tupleOK (2 + 1) 11) 20 4 = true := by
  decide +kernel

private theorem block_3_11_6 :
    firstFrom ((2 + 1 + 1) * 11) 2 (tupleOK (2 + 1) 11) 24 4 = true := by
  decide +kernel

private theorem block_3_11_7 :
    firstFrom ((2 + 1 + 1) * 11) 2 (tupleOK (2 + 1) 11) 28 4 = true := by
  decide +kernel

private theorem block_3_11_8 :
    firstFrom ((2 + 1 + 1) * 11) 2 (tupleOK (2 + 1) 11) 32 4 = true := by
  decide +kernel

private theorem block_3_11_9 :
    firstFrom ((2 + 1 + 1) * 11) 2 (tupleOK (2 + 1) 11) 36 4 = true := by
  decide +kernel

private theorem block_3_11_10 :
    firstFrom ((2 + 1 + 1) * 11) 2 (tupleOK (2 + 1) 11) 40 4 = true := by
  decide +kernel

theorem residue_check_3_11 : residue_check (2 + 1) 11 :=
  residue_check_of_blocks 2 11 (firstFrom_append _ _ _ 40 0 4 (firstFrom_append _ _ _ 36 0 4 (firstFrom_append _ _ _ 32 0 4 (firstFrom_append _ _ _ 28 0 4 (firstFrom_append _ _ _ 24 0 4 (firstFrom_append _ _ _ 20 0 4 (firstFrom_append _ _ _ 16 0 4 (firstFrom_append _ _ _ 12 0 4 (firstFrom_append _ _ _ 8 0 4 (firstFrom_append _ _ _ 4 0 4 block_3_11_0 block_3_11_1) block_3_11_2) block_3_11_3) block_3_11_4) block_3_11_5) block_3_11_6) block_3_11_7) block_3_11_8) block_3_11_9) block_3_11_10)

private theorem block_3_13_0 :
    firstFrom ((2 + 1 + 1) * 13) 2 (tupleOK (2 + 1) 13) 0 4 = true := by
  decide +kernel

private theorem block_3_13_1 :
    firstFrom ((2 + 1 + 1) * 13) 2 (tupleOK (2 + 1) 13) 4 4 = true := by
  decide +kernel

private theorem block_3_13_2 :
    firstFrom ((2 + 1 + 1) * 13) 2 (tupleOK (2 + 1) 13) 8 4 = true := by
  decide +kernel

private theorem block_3_13_3 :
    firstFrom ((2 + 1 + 1) * 13) 2 (tupleOK (2 + 1) 13) 12 4 = true := by
  decide +kernel

private theorem block_3_13_4 :
    firstFrom ((2 + 1 + 1) * 13) 2 (tupleOK (2 + 1) 13) 16 4 = true := by
  decide +kernel

private theorem block_3_13_5 :
    firstFrom ((2 + 1 + 1) * 13) 2 (tupleOK (2 + 1) 13) 20 4 = true := by
  decide +kernel

private theorem block_3_13_6 :
    firstFrom ((2 + 1 + 1) * 13) 2 (tupleOK (2 + 1) 13) 24 4 = true := by
  decide +kernel

private theorem block_3_13_7 :
    firstFrom ((2 + 1 + 1) * 13) 2 (tupleOK (2 + 1) 13) 28 4 = true := by
  decide +kernel

private theorem block_3_13_8 :
    firstFrom ((2 + 1 + 1) * 13) 2 (tupleOK (2 + 1) 13) 32 4 = true := by
  decide +kernel

private theorem block_3_13_9 :
    firstFrom ((2 + 1 + 1) * 13) 2 (tupleOK (2 + 1) 13) 36 4 = true := by
  decide +kernel

private theorem block_3_13_10 :
    firstFrom ((2 + 1 + 1) * 13) 2 (tupleOK (2 + 1) 13) 40 4 = true := by
  decide +kernel

private theorem block_3_13_11 :
    firstFrom ((2 + 1 + 1) * 13) 2 (tupleOK (2 + 1) 13) 44 4 = true := by
  decide +kernel

private theorem block_3_13_12 :
    firstFrom ((2 + 1 + 1) * 13) 2 (tupleOK (2 + 1) 13) 48 4 = true := by
  decide +kernel

theorem residue_check_3_13 : residue_check (2 + 1) 13 :=
  residue_check_of_blocks 2 13 (firstFrom_append _ _ _ 48 0 4 (firstFrom_append _ _ _ 44 0 4 (firstFrom_append _ _ _ 40 0 4 (firstFrom_append _ _ _ 36 0 4 (firstFrom_append _ _ _ 32 0 4 (firstFrom_append _ _ _ 28 0 4 (firstFrom_append _ _ _ 24 0 4 (firstFrom_append _ _ _ 20 0 4 (firstFrom_append _ _ _ 16 0 4 (firstFrom_append _ _ _ 12 0 4 (firstFrom_append _ _ _ 8 0 4 (firstFrom_append _ _ _ 4 0 4 block_3_13_0 block_3_13_1) block_3_13_2) block_3_13_3) block_3_13_4) block_3_13_5) block_3_13_6) block_3_13_7) block_3_13_8) block_3_13_9) block_3_13_10) block_3_13_11) block_3_13_12)

private theorem block_4_5_0 :
    firstFrom ((3 + 1 + 1) * 5) 3 (tupleOK (3 + 1) 5) 0 1 = true := by
  decide +kernel

private theorem block_4_5_1 :
    firstFrom ((3 + 1 + 1) * 5) 3 (tupleOK (3 + 1) 5) 1 1 = true := by
  decide +kernel

private theorem block_4_5_2 :
    firstFrom ((3 + 1 + 1) * 5) 3 (tupleOK (3 + 1) 5) 2 1 = true := by
  decide +kernel

private theorem block_4_5_3 :
    firstFrom ((3 + 1 + 1) * 5) 3 (tupleOK (3 + 1) 5) 3 1 = true := by
  decide +kernel

private theorem block_4_5_4 :
    firstFrom ((3 + 1 + 1) * 5) 3 (tupleOK (3 + 1) 5) 4 1 = true := by
  decide +kernel

private theorem block_4_5_5 :
    firstFrom ((3 + 1 + 1) * 5) 3 (tupleOK (3 + 1) 5) 5 1 = true := by
  decide +kernel

private theorem block_4_5_6 :
    firstFrom ((3 + 1 + 1) * 5) 3 (tupleOK (3 + 1) 5) 6 1 = true := by
  decide +kernel

private theorem block_4_5_7 :
    firstFrom ((3 + 1 + 1) * 5) 3 (tupleOK (3 + 1) 5) 7 1 = true := by
  decide +kernel

private theorem block_4_5_8 :
    firstFrom ((3 + 1 + 1) * 5) 3 (tupleOK (3 + 1) 5) 8 1 = true := by
  decide +kernel

private theorem block_4_5_9 :
    firstFrom ((3 + 1 + 1) * 5) 3 (tupleOK (3 + 1) 5) 9 1 = true := by
  decide +kernel

private theorem block_4_5_10 :
    firstFrom ((3 + 1 + 1) * 5) 3 (tupleOK (3 + 1) 5) 10 1 = true := by
  decide +kernel

private theorem block_4_5_11 :
    firstFrom ((3 + 1 + 1) * 5) 3 (tupleOK (3 + 1) 5) 11 1 = true := by
  decide +kernel

private theorem block_4_5_12 :
    firstFrom ((3 + 1 + 1) * 5) 3 (tupleOK (3 + 1) 5) 12 1 = true := by
  decide +kernel

private theorem block_4_5_13 :
    firstFrom ((3 + 1 + 1) * 5) 3 (tupleOK (3 + 1) 5) 13 1 = true := by
  decide +kernel

private theorem block_4_5_14 :
    firstFrom ((3 + 1 + 1) * 5) 3 (tupleOK (3 + 1) 5) 14 1 = true := by
  decide +kernel

private theorem block_4_5_15 :
    firstFrom ((3 + 1 + 1) * 5) 3 (tupleOK (3 + 1) 5) 15 1 = true := by
  decide +kernel

private theorem block_4_5_16 :
    firstFrom ((3 + 1 + 1) * 5) 3 (tupleOK (3 + 1) 5) 16 1 = true := by
  decide +kernel

private theorem block_4_5_17 :
    firstFrom ((3 + 1 + 1) * 5) 3 (tupleOK (3 + 1) 5) 17 1 = true := by
  decide +kernel

private theorem block_4_5_18 :
    firstFrom ((3 + 1 + 1) * 5) 3 (tupleOK (3 + 1) 5) 18 1 = true := by
  decide +kernel

private theorem block_4_5_19 :
    firstFrom ((3 + 1 + 1) * 5) 3 (tupleOK (3 + 1) 5) 19 1 = true := by
  decide +kernel

private theorem block_4_5_20 :
    firstFrom ((3 + 1 + 1) * 5) 3 (tupleOK (3 + 1) 5) 20 1 = true := by
  decide +kernel

private theorem block_4_5_21 :
    firstFrom ((3 + 1 + 1) * 5) 3 (tupleOK (3 + 1) 5) 21 1 = true := by
  decide +kernel

private theorem block_4_5_22 :
    firstFrom ((3 + 1 + 1) * 5) 3 (tupleOK (3 + 1) 5) 22 1 = true := by
  decide +kernel

private theorem block_4_5_23 :
    firstFrom ((3 + 1 + 1) * 5) 3 (tupleOK (3 + 1) 5) 23 1 = true := by
  decide +kernel

private theorem block_4_5_24 :
    firstFrom ((3 + 1 + 1) * 5) 3 (tupleOK (3 + 1) 5) 24 1 = true := by
  decide +kernel

theorem residue_check_4_5 : residue_check (3 + 1) 5 :=
  residue_check_of_blocks 3 5 (firstFrom_append _ _ _ 24 0 1 (firstFrom_append _ _ _ 23 0 1 (firstFrom_append _ _ _ 22 0 1 (firstFrom_append _ _ _ 21 0 1 (firstFrom_append _ _ _ 20 0 1 (firstFrom_append _ _ _ 19 0 1 (firstFrom_append _ _ _ 18 0 1 (firstFrom_append _ _ _ 17 0 1 (firstFrom_append _ _ _ 16 0 1 (firstFrom_append _ _ _ 15 0 1 (firstFrom_append _ _ _ 14 0 1 (firstFrom_append _ _ _ 13 0 1 (firstFrom_append _ _ _ 12 0 1 (firstFrom_append _ _ _ 11 0 1 (firstFrom_append _ _ _ 10 0 1 (firstFrom_append _ _ _ 9 0 1 (firstFrom_append _ _ _ 8 0 1 (firstFrom_append _ _ _ 7 0 1 (firstFrom_append _ _ _ 6 0 1 (firstFrom_append _ _ _ 5 0 1 (firstFrom_append _ _ _ 4 0 1 (firstFrom_append _ _ _ 3 0 1 (firstFrom_append _ _ _ 2 0 1 (firstFrom_append _ _ _ 1 0 1 block_4_5_0 block_4_5_1) block_4_5_2) block_4_5_3) block_4_5_4) block_4_5_5) block_4_5_6) block_4_5_7) block_4_5_8) block_4_5_9) block_4_5_10) block_4_5_11) block_4_5_12) block_4_5_13) block_4_5_14) block_4_5_15) block_4_5_16) block_4_5_17) block_4_5_18) block_4_5_19) block_4_5_20) block_4_5_21) block_4_5_22) block_4_5_23) block_4_5_24)

/-- **The checks for four and five runners**, proved by the kernel pass. -/
theorem small_field_checks_holds : small_field_checks :=
  ⟨residue_check_3_2, residue_check_3_3, residue_check_3_7, residue_check_3_11, residue_check_3_13, residue_check_4_5⟩

end RNS.ResidueReduction

#print axioms RNS.ResidueReduction.small_field_checks_holds
