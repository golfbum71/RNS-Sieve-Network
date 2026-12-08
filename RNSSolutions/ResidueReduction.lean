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

theorem far_congr (n m : ℕ) (y y' : ℤ) (h : y % (m : ℤ) = y' % (m : ℤ)) :
    far n m y ↔ far n m y' := by
  unfold far
  rw [h]

theorem far_mod_holds : far_mod := by
  intro n m y
  exact far_congr n m _ _ (Int.emod_emod y m)

/-- A number is its remainder plus a multiple of the modulus, so anything
dividing the modulus and the remainder divides the number. -/
theorem dvd_of_dvd_emod {d y m : ℤ} (hm : d ∣ m) (hr : d ∣ y % m) : d ∣ y := by
  have h := Int.emod_add_ediv_mul y m
  rw [← h]
  exact dvd_add hr (dvd_mul_of_dvd_right hm _)

theorem residue_check_forces_divisor_step (hTS : RNS.TeamShift.team_shift) :
    residue_check_forces_divisor := by
  intro k p hk hp hLR hcheck S hcard h0 hgcd hS
  by_contra hnone
  have hnd : ∀ v ∈ S, ¬ (p : ℤ) ∣ v := fun v hv h => hnone ⟨v, hv, h⟩
  set Mn : ℕ := (k + 1) * p with hMn
  have hMpos : 0 < Mn := Nat.mul_pos (by omega) hp
  have hM : (0 : ℤ) < (Mn : ℤ) := by exact_mod_cast hMpos
  have hpM : (p : ℤ) ∣ (Mn : ℤ) := ⟨(k + 1 : ℕ), by rw [hMn]; push_cast; ring⟩
  set f : ℤ → ℤ := fun v => v % (Mn : ℤ) with hf
  set R : Multiset ℤ := S.val.map f with hR
  have hRcard : Multiset.card R = k := by
    rw [hR, Multiset.card_map]
    exact hcard
  -- the remainders meet the size and wheel conditions
  have hRent : ∀ r ∈ R, 0 ≤ r ∧ r < (Mn : ℤ) ∧ ¬ (p : ℤ) ∣ r := by
    intro r hr
    obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp hr
    refine ⟨Int.emod_nonneg v (ne_of_gt hM), Int.emod_lt_of_pos v hM, ?_⟩
    intro hpr
    exact hnd v (Finset.mem_val.mp hv) (dvd_of_dvd_emod hpM (show (p : ℤ) ∣ v % (Mn : ℤ) from hpr))
  -- leaving out one speed, the rest share no factor with the modulus
  have hRgcd : ∀ r ∈ R, Int.gcd (R.erase r).gcd (Mn : ℤ) = 1 := by
    intro r hr
    obtain ⟨u, hu', rfl⟩ := Multiset.mem_map.mp hr
    have hu : u ∈ S := Finset.mem_val.mp hu'
    have herase : R.erase (f u) = (S.erase u).val.map f := by
      rw [hR, Finset.erase_val, Multiset.map_erase_of_mem f S.val hu']
    set q : ℤ := (Int.gcd (R.erase (f u)).gcd (Mn : ℤ) : ℤ) with hq
    have hqA : q ∣ (R.erase (f u)).gcd := Int.gcd_dvd_left _ _
    have hqM : q ∣ (Mn : ℤ) := Int.gcd_dvd_right _ _
    have hqT : ∀ v ∈ S.erase u, q ∣ v := by
      intro v hv
      have hmem : f v ∈ R.erase (f u) := by
        rw [herase]
        exact Multiset.mem_map_of_mem f (Finset.mem_val.mpr hv)
      exact dvd_of_dvd_emod hqM (show q ∣ v % (Mn : ℤ) from dvd_trans hqA (Multiset.gcd_dvd hmem))
    by_cases hqu : q ∣ u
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
    · exfalso
      apply hS
      have hTcard : (S.erase u).card = k - 1 := by
        rw [Finset.card_erase_of_mem hu, hcard]
      have hT0 : 0 ∉ S.erase u := fun h => h0 (Finset.mem_of_mem_erase h)
      have hTlonely : has_lonely_time (S.erase u) := hLR (S.erase u) hT0 (by omega)
      have := hTS (S.erase u) u q (by omega) (Finset.notMem_erase u S) hqT hqu hTlonely
      rwa [Finset.insert_erase hu] at this
  -- the check gives a time, and only remainders matter
  obtain ⟨t, ht⟩ := hcheck R hRcard hRent hRgcd
  apply hS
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
every runner far from the start. `allTuples` runs through every list of a
given length with entries below the modulus, and `allFrom` splits the first
entry into blocks so that no single kernel check is large. The soundness
lemma `residue_check_of_blocks` turns a passing pass into `residue_check`;
every multiset of remainders is the multiset of some list, and every list
with entries below the modulus is visited.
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

/-- Every list of length `j` with entries below `m`, put in front of `acc`. -/
def allTuples (m : ℕ) (P : List ℤ → Bool) : ℕ → List ℤ → Bool
  | 0, acc => P acc
  | j + 1, acc => (List.range m).all fun a => allTuples m P j ((a : ℤ) :: acc)

/-- The first entry running from `lo` through `lo + c - 1`. -/
def allFrom (m : ℕ) (P : List ℤ → Bool) (j : ℕ) (acc : List ℤ) : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, c + 1 => allTuples m P j ((lo : ℤ) :: acc) && allFrom m P j acc (lo + 1) c

theorem allTuples_spec (m : ℕ) (P : List ℤ → Bool) :
    ∀ (j : ℕ) (acc : List ℤ), allTuples m P j acc = true →
      ∀ l : List ℤ, l.length = j → (∀ r ∈ l, 0 ≤ r ∧ r < (m : ℤ)) →
        P (l.reverse ++ acc) = true := by
  intro j
  induction j with
  | zero =>
    intro acc h l hl _
    cases l with
    | nil => simpa [allTuples] using h
    | cons b l' => simp at hl
  | succ j ih =>
    intro acc h l hl hb
    cases l with
    | nil => simp at hl
    | cons b l' =>
      have hb0 := hb b (by simp)
      obtain ⟨a, rfl⟩ : ∃ a : ℕ, b = (a : ℤ) := ⟨b.toNat, (Int.toNat_of_nonneg hb0.1).symm⟩
      have ha : a ∈ List.range m := List.mem_range.mpr (by omega)
      simp only [allTuples] at h
      have h' : allTuples m P j ((a : ℤ) :: acc) = true := List.all_eq_true.mp h a ha
      have := ih ((a : ℤ) :: acc) h' l' (by simpa using hl)
        (fun r hr => hb r (List.mem_cons_of_mem _ hr))
      simpa [List.reverse_cons, List.append_assoc] using this

theorem allFrom_spec (m : ℕ) (P : List ℤ → Bool) (j : ℕ) (acc : List ℤ) :
    ∀ (c lo : ℕ), allFrom m P j acc lo c = true →
      ∀ a, lo ≤ a → a < lo + c → allTuples m P j ((a : ℤ) :: acc) = true := by
  intro c
  induction c with
  | zero => intro lo _ a h1 h2; omega
  | succ c ih =>
    intro lo h a h1 h2
    simp only [allFrom, Bool.and_eq_true] at h
    by_cases hal : a = lo
    · subst hal; exact h.1
    · exact ih (lo + 1) h.2 a (by omega) (by omega)

theorem allFrom_append (m : ℕ) (P : List ℤ → Bool) (j : ℕ) (acc : List ℤ) :
    ∀ (c1 lo c2 : ℕ), allFrom m P j acc lo c1 = true →
      allFrom m P j acc (lo + c1) c2 = true → allFrom m P j acc lo (c1 + c2) = true := by
  intro c1
  induction c1 with
  | zero => intro lo c2 _ h2; simpa using h2
  | succ c1 ih =>
    intro lo c2 h1 h2
    rw [show c1 + 1 + c2 = (c1 + c2) + 1 by omega]
    simp only [allFrom, Bool.and_eq_true] at h1 ⊢
    refine ⟨h1.1, ih (lo + 1) c2 h1.2 ?_⟩
    rw [show lo + 1 + c1 = lo + (c1 + 1) by omega]
    exact h2

/-- **Soundness.** If every list of remainders (first entry from 0 up to the
modulus, then `j` more) passes `tupleOK`, the residue check holds. -/
theorem residue_check_of_blocks (j p : ℕ)
    (h : allFrom ((j + 1 + 1) * p) (tupleOK (j + 1) p) j [] 0 ((j + 1 + 1) * p) = true) :
    residue_check (j + 1) p := by
  intro R hcard hR hg
  obtain ⟨l, rfl⟩ := Quot.exists_rep R
  have hl : l.length = j + 1 := hcard
  have hb : ∀ r ∈ l.reverse, 0 ≤ r ∧ r < ((((j + 1 + 1) * p : ℕ) : ℤ)) := by
    intro r hr
    have hr' : r ∈ l := List.mem_reverse.mp hr
    exact ⟨(hR r hr').1, (hR r hr').2.1⟩
  have hall : allTuples ((j + 1 + 1) * p) (tupleOK (j + 1) p) (j + 1) [] = true := by
    simp only [allTuples]
    refine List.all_eq_true.mpr (fun a ha => ?_)
    exact allFrom_spec _ _ j [] _ 0 h a (Nat.zero_le a) (by simpa using List.mem_range.mp ha)
  have ht := allTuples_spec _ _ (j + 1) [] hall l.reverse (by simpa using hl) hb
  simp only [List.reverse_reverse, List.append_nil] at ht
  unfold tupleOK at ht
  have h1 : (l.all fun r => decide (0 ≤ r ∧ r < ((((j + 1 + 1) * p : ℕ) : ℤ)) ∧
      ¬ (p : ℤ) ∣ r)) = true :=
    List.all_eq_true.mpr (fun r hr => decide_eq_true (hR r hr))
  have h2 : (l.all fun r => decide (Int.gcd ((l : Multiset ℤ).erase r).gcd
      ((((j + 1 + 1) * p : ℕ) : ℤ)) = 1)) = true :=
    List.all_eq_true.mpr (fun r hr => decide_eq_true (hg r hr))
  have key : ∀ (x y z : Bool), (!x || !y || z) = true → x = true → y = true → z = true := by
    decide
  have hz := key _ _ _ ht h1 h2
  obtain ⟨t, -, htt⟩ := List.any_eq_true.mp hz
  exact ⟨(t : ℤ), fun r hr => of_decide_eq_true (List.all_eq_true.mp htt r hr)⟩

private theorem block_3_2_0 :
    allFrom ((2 + 1 + 1) * 2) (tupleOK (2 + 1) 2) 2 [] 0 1 = true := by
  decide +kernel

private theorem block_3_2_1 :
    allFrom ((2 + 1 + 1) * 2) (tupleOK (2 + 1) 2) 2 [] 1 1 = true := by
  decide +kernel

private theorem block_3_2_2 :
    allFrom ((2 + 1 + 1) * 2) (tupleOK (2 + 1) 2) 2 [] 2 1 = true := by
  decide +kernel

private theorem block_3_2_3 :
    allFrom ((2 + 1 + 1) * 2) (tupleOK (2 + 1) 2) 2 [] 3 1 = true := by
  decide +kernel

private theorem block_3_2_4 :
    allFrom ((2 + 1 + 1) * 2) (tupleOK (2 + 1) 2) 2 [] 4 1 = true := by
  decide +kernel

private theorem block_3_2_5 :
    allFrom ((2 + 1 + 1) * 2) (tupleOK (2 + 1) 2) 2 [] 5 1 = true := by
  decide +kernel

private theorem block_3_2_6 :
    allFrom ((2 + 1 + 1) * 2) (tupleOK (2 + 1) 2) 2 [] 6 1 = true := by
  decide +kernel

private theorem block_3_2_7 :
    allFrom ((2 + 1 + 1) * 2) (tupleOK (2 + 1) 2) 2 [] 7 1 = true := by
  decide +kernel

theorem residue_check_3_2 : residue_check (2 + 1) 2 :=
  residue_check_of_blocks 2 2 (allFrom_append _ _ _ _ 7 0 1 (allFrom_append _ _ _ _ 6 0 1 (allFrom_append _ _ _ _ 5 0 1 (allFrom_append _ _ _ _ 4 0 1 (allFrom_append _ _ _ _ 3 0 1 (allFrom_append _ _ _ _ 2 0 1 (allFrom_append _ _ _ _ 1 0 1 block_3_2_0 block_3_2_1) block_3_2_2) block_3_2_3) block_3_2_4) block_3_2_5) block_3_2_6) block_3_2_7)

private theorem block_3_3_0 :
    allFrom ((2 + 1 + 1) * 3) (tupleOK (2 + 1) 3) 2 [] 0 1 = true := by
  decide +kernel

private theorem block_3_3_1 :
    allFrom ((2 + 1 + 1) * 3) (tupleOK (2 + 1) 3) 2 [] 1 1 = true := by
  decide +kernel

private theorem block_3_3_2 :
    allFrom ((2 + 1 + 1) * 3) (tupleOK (2 + 1) 3) 2 [] 2 1 = true := by
  decide +kernel

private theorem block_3_3_3 :
    allFrom ((2 + 1 + 1) * 3) (tupleOK (2 + 1) 3) 2 [] 3 1 = true := by
  decide +kernel

private theorem block_3_3_4 :
    allFrom ((2 + 1 + 1) * 3) (tupleOK (2 + 1) 3) 2 [] 4 1 = true := by
  decide +kernel

private theorem block_3_3_5 :
    allFrom ((2 + 1 + 1) * 3) (tupleOK (2 + 1) 3) 2 [] 5 1 = true := by
  decide +kernel

private theorem block_3_3_6 :
    allFrom ((2 + 1 + 1) * 3) (tupleOK (2 + 1) 3) 2 [] 6 1 = true := by
  decide +kernel

private theorem block_3_3_7 :
    allFrom ((2 + 1 + 1) * 3) (tupleOK (2 + 1) 3) 2 [] 7 1 = true := by
  decide +kernel

private theorem block_3_3_8 :
    allFrom ((2 + 1 + 1) * 3) (tupleOK (2 + 1) 3) 2 [] 8 1 = true := by
  decide +kernel

private theorem block_3_3_9 :
    allFrom ((2 + 1 + 1) * 3) (tupleOK (2 + 1) 3) 2 [] 9 1 = true := by
  decide +kernel

private theorem block_3_3_10 :
    allFrom ((2 + 1 + 1) * 3) (tupleOK (2 + 1) 3) 2 [] 10 1 = true := by
  decide +kernel

private theorem block_3_3_11 :
    allFrom ((2 + 1 + 1) * 3) (tupleOK (2 + 1) 3) 2 [] 11 1 = true := by
  decide +kernel

theorem residue_check_3_3 : residue_check (2 + 1) 3 :=
  residue_check_of_blocks 2 3 (allFrom_append _ _ _ _ 11 0 1 (allFrom_append _ _ _ _ 10 0 1 (allFrom_append _ _ _ _ 9 0 1 (allFrom_append _ _ _ _ 8 0 1 (allFrom_append _ _ _ _ 7 0 1 (allFrom_append _ _ _ _ 6 0 1 (allFrom_append _ _ _ _ 5 0 1 (allFrom_append _ _ _ _ 4 0 1 (allFrom_append _ _ _ _ 3 0 1 (allFrom_append _ _ _ _ 2 0 1 (allFrom_append _ _ _ _ 1 0 1 block_3_3_0 block_3_3_1) block_3_3_2) block_3_3_3) block_3_3_4) block_3_3_5) block_3_3_6) block_3_3_7) block_3_3_8) block_3_3_9) block_3_3_10) block_3_3_11)

private theorem block_3_7_0 :
    allFrom ((2 + 1 + 1) * 7) (tupleOK (2 + 1) 7) 2 [] 0 7 = true := by
  decide +kernel

private theorem block_3_7_1 :
    allFrom ((2 + 1 + 1) * 7) (tupleOK (2 + 1) 7) 2 [] 7 7 = true := by
  decide +kernel

private theorem block_3_7_2 :
    allFrom ((2 + 1 + 1) * 7) (tupleOK (2 + 1) 7) 2 [] 14 7 = true := by
  decide +kernel

private theorem block_3_7_3 :
    allFrom ((2 + 1 + 1) * 7) (tupleOK (2 + 1) 7) 2 [] 21 7 = true := by
  decide +kernel

theorem residue_check_3_7 : residue_check (2 + 1) 7 :=
  residue_check_of_blocks 2 7 (allFrom_append _ _ _ _ 21 0 7 (allFrom_append _ _ _ _ 14 0 7 (allFrom_append _ _ _ _ 7 0 7 block_3_7_0 block_3_7_1) block_3_7_2) block_3_7_3)

private theorem block_3_11_0 :
    allFrom ((2 + 1 + 1) * 11) (tupleOK (2 + 1) 11) 2 [] 0 4 = true := by
  decide +kernel

private theorem block_3_11_1 :
    allFrom ((2 + 1 + 1) * 11) (tupleOK (2 + 1) 11) 2 [] 4 4 = true := by
  decide +kernel

private theorem block_3_11_2 :
    allFrom ((2 + 1 + 1) * 11) (tupleOK (2 + 1) 11) 2 [] 8 4 = true := by
  decide +kernel

private theorem block_3_11_3 :
    allFrom ((2 + 1 + 1) * 11) (tupleOK (2 + 1) 11) 2 [] 12 4 = true := by
  decide +kernel

private theorem block_3_11_4 :
    allFrom ((2 + 1 + 1) * 11) (tupleOK (2 + 1) 11) 2 [] 16 4 = true := by
  decide +kernel

private theorem block_3_11_5 :
    allFrom ((2 + 1 + 1) * 11) (tupleOK (2 + 1) 11) 2 [] 20 4 = true := by
  decide +kernel

private theorem block_3_11_6 :
    allFrom ((2 + 1 + 1) * 11) (tupleOK (2 + 1) 11) 2 [] 24 4 = true := by
  decide +kernel

private theorem block_3_11_7 :
    allFrom ((2 + 1 + 1) * 11) (tupleOK (2 + 1) 11) 2 [] 28 4 = true := by
  decide +kernel

private theorem block_3_11_8 :
    allFrom ((2 + 1 + 1) * 11) (tupleOK (2 + 1) 11) 2 [] 32 4 = true := by
  decide +kernel

private theorem block_3_11_9 :
    allFrom ((2 + 1 + 1) * 11) (tupleOK (2 + 1) 11) 2 [] 36 4 = true := by
  decide +kernel

private theorem block_3_11_10 :
    allFrom ((2 + 1 + 1) * 11) (tupleOK (2 + 1) 11) 2 [] 40 4 = true := by
  decide +kernel

theorem residue_check_3_11 : residue_check (2 + 1) 11 :=
  residue_check_of_blocks 2 11 (allFrom_append _ _ _ _ 40 0 4 (allFrom_append _ _ _ _ 36 0 4 (allFrom_append _ _ _ _ 32 0 4 (allFrom_append _ _ _ _ 28 0 4 (allFrom_append _ _ _ _ 24 0 4 (allFrom_append _ _ _ _ 20 0 4 (allFrom_append _ _ _ _ 16 0 4 (allFrom_append _ _ _ _ 12 0 4 (allFrom_append _ _ _ _ 8 0 4 (allFrom_append _ _ _ _ 4 0 4 block_3_11_0 block_3_11_1) block_3_11_2) block_3_11_3) block_3_11_4) block_3_11_5) block_3_11_6) block_3_11_7) block_3_11_8) block_3_11_9) block_3_11_10)

private theorem block_3_13_0 :
    allFrom ((2 + 1 + 1) * 13) (tupleOK (2 + 1) 13) 2 [] 0 4 = true := by
  decide +kernel

private theorem block_3_13_1 :
    allFrom ((2 + 1 + 1) * 13) (tupleOK (2 + 1) 13) 2 [] 4 4 = true := by
  decide +kernel

private theorem block_3_13_2 :
    allFrom ((2 + 1 + 1) * 13) (tupleOK (2 + 1) 13) 2 [] 8 4 = true := by
  decide +kernel

private theorem block_3_13_3 :
    allFrom ((2 + 1 + 1) * 13) (tupleOK (2 + 1) 13) 2 [] 12 4 = true := by
  decide +kernel

private theorem block_3_13_4 :
    allFrom ((2 + 1 + 1) * 13) (tupleOK (2 + 1) 13) 2 [] 16 4 = true := by
  decide +kernel

private theorem block_3_13_5 :
    allFrom ((2 + 1 + 1) * 13) (tupleOK (2 + 1) 13) 2 [] 20 4 = true := by
  decide +kernel

private theorem block_3_13_6 :
    allFrom ((2 + 1 + 1) * 13) (tupleOK (2 + 1) 13) 2 [] 24 4 = true := by
  decide +kernel

private theorem block_3_13_7 :
    allFrom ((2 + 1 + 1) * 13) (tupleOK (2 + 1) 13) 2 [] 28 4 = true := by
  decide +kernel

private theorem block_3_13_8 :
    allFrom ((2 + 1 + 1) * 13) (tupleOK (2 + 1) 13) 2 [] 32 4 = true := by
  decide +kernel

private theorem block_3_13_9 :
    allFrom ((2 + 1 + 1) * 13) (tupleOK (2 + 1) 13) 2 [] 36 4 = true := by
  decide +kernel

private theorem block_3_13_10 :
    allFrom ((2 + 1 + 1) * 13) (tupleOK (2 + 1) 13) 2 [] 40 4 = true := by
  decide +kernel

private theorem block_3_13_11 :
    allFrom ((2 + 1 + 1) * 13) (tupleOK (2 + 1) 13) 2 [] 44 4 = true := by
  decide +kernel

private theorem block_3_13_12 :
    allFrom ((2 + 1 + 1) * 13) (tupleOK (2 + 1) 13) 2 [] 48 4 = true := by
  decide +kernel

theorem residue_check_3_13 : residue_check (2 + 1) 13 :=
  residue_check_of_blocks 2 13 (allFrom_append _ _ _ _ 48 0 4 (allFrom_append _ _ _ _ 44 0 4 (allFrom_append _ _ _ _ 40 0 4 (allFrom_append _ _ _ _ 36 0 4 (allFrom_append _ _ _ _ 32 0 4 (allFrom_append _ _ _ _ 28 0 4 (allFrom_append _ _ _ _ 24 0 4 (allFrom_append _ _ _ _ 20 0 4 (allFrom_append _ _ _ _ 16 0 4 (allFrom_append _ _ _ _ 12 0 4 (allFrom_append _ _ _ _ 8 0 4 (allFrom_append _ _ _ _ 4 0 4 block_3_13_0 block_3_13_1) block_3_13_2) block_3_13_3) block_3_13_4) block_3_13_5) block_3_13_6) block_3_13_7) block_3_13_8) block_3_13_9) block_3_13_10) block_3_13_11) block_3_13_12)

private theorem block_4_5_0 :
    allFrom ((3 + 1 + 1) * 5) (tupleOK (3 + 1) 5) 3 [] 0 1 = true := by
  decide +kernel

private theorem block_4_5_1 :
    allFrom ((3 + 1 + 1) * 5) (tupleOK (3 + 1) 5) 3 [] 1 1 = true := by
  decide +kernel

private theorem block_4_5_2 :
    allFrom ((3 + 1 + 1) * 5) (tupleOK (3 + 1) 5) 3 [] 2 1 = true := by
  decide +kernel

private theorem block_4_5_3 :
    allFrom ((3 + 1 + 1) * 5) (tupleOK (3 + 1) 5) 3 [] 3 1 = true := by
  decide +kernel

private theorem block_4_5_4 :
    allFrom ((3 + 1 + 1) * 5) (tupleOK (3 + 1) 5) 3 [] 4 1 = true := by
  decide +kernel

private theorem block_4_5_5 :
    allFrom ((3 + 1 + 1) * 5) (tupleOK (3 + 1) 5) 3 [] 5 1 = true := by
  decide +kernel

private theorem block_4_5_6 :
    allFrom ((3 + 1 + 1) * 5) (tupleOK (3 + 1) 5) 3 [] 6 1 = true := by
  decide +kernel

private theorem block_4_5_7 :
    allFrom ((3 + 1 + 1) * 5) (tupleOK (3 + 1) 5) 3 [] 7 1 = true := by
  decide +kernel

private theorem block_4_5_8 :
    allFrom ((3 + 1 + 1) * 5) (tupleOK (3 + 1) 5) 3 [] 8 1 = true := by
  decide +kernel

private theorem block_4_5_9 :
    allFrom ((3 + 1 + 1) * 5) (tupleOK (3 + 1) 5) 3 [] 9 1 = true := by
  decide +kernel

private theorem block_4_5_10 :
    allFrom ((3 + 1 + 1) * 5) (tupleOK (3 + 1) 5) 3 [] 10 1 = true := by
  decide +kernel

private theorem block_4_5_11 :
    allFrom ((3 + 1 + 1) * 5) (tupleOK (3 + 1) 5) 3 [] 11 1 = true := by
  decide +kernel

private theorem block_4_5_12 :
    allFrom ((3 + 1 + 1) * 5) (tupleOK (3 + 1) 5) 3 [] 12 1 = true := by
  decide +kernel

private theorem block_4_5_13 :
    allFrom ((3 + 1 + 1) * 5) (tupleOK (3 + 1) 5) 3 [] 13 1 = true := by
  decide +kernel

private theorem block_4_5_14 :
    allFrom ((3 + 1 + 1) * 5) (tupleOK (3 + 1) 5) 3 [] 14 1 = true := by
  decide +kernel

private theorem block_4_5_15 :
    allFrom ((3 + 1 + 1) * 5) (tupleOK (3 + 1) 5) 3 [] 15 1 = true := by
  decide +kernel

private theorem block_4_5_16 :
    allFrom ((3 + 1 + 1) * 5) (tupleOK (3 + 1) 5) 3 [] 16 1 = true := by
  decide +kernel

private theorem block_4_5_17 :
    allFrom ((3 + 1 + 1) * 5) (tupleOK (3 + 1) 5) 3 [] 17 1 = true := by
  decide +kernel

private theorem block_4_5_18 :
    allFrom ((3 + 1 + 1) * 5) (tupleOK (3 + 1) 5) 3 [] 18 1 = true := by
  decide +kernel

private theorem block_4_5_19 :
    allFrom ((3 + 1 + 1) * 5) (tupleOK (3 + 1) 5) 3 [] 19 1 = true := by
  decide +kernel

private theorem block_4_5_20 :
    allFrom ((3 + 1 + 1) * 5) (tupleOK (3 + 1) 5) 3 [] 20 1 = true := by
  decide +kernel

private theorem block_4_5_21 :
    allFrom ((3 + 1 + 1) * 5) (tupleOK (3 + 1) 5) 3 [] 21 1 = true := by
  decide +kernel

private theorem block_4_5_22 :
    allFrom ((3 + 1 + 1) * 5) (tupleOK (3 + 1) 5) 3 [] 22 1 = true := by
  decide +kernel

private theorem block_4_5_23 :
    allFrom ((3 + 1 + 1) * 5) (tupleOK (3 + 1) 5) 3 [] 23 1 = true := by
  decide +kernel

private theorem block_4_5_24 :
    allFrom ((3 + 1 + 1) * 5) (tupleOK (3 + 1) 5) 3 [] 24 1 = true := by
  decide +kernel

theorem residue_check_4_5 : residue_check (3 + 1) 5 :=
  residue_check_of_blocks 3 5 (allFrom_append _ _ _ _ 24 0 1 (allFrom_append _ _ _ _ 23 0 1 (allFrom_append _ _ _ _ 22 0 1 (allFrom_append _ _ _ _ 21 0 1 (allFrom_append _ _ _ _ 20 0 1 (allFrom_append _ _ _ _ 19 0 1 (allFrom_append _ _ _ _ 18 0 1 (allFrom_append _ _ _ _ 17 0 1 (allFrom_append _ _ _ _ 16 0 1 (allFrom_append _ _ _ _ 15 0 1 (allFrom_append _ _ _ _ 14 0 1 (allFrom_append _ _ _ _ 13 0 1 (allFrom_append _ _ _ _ 12 0 1 (allFrom_append _ _ _ _ 11 0 1 (allFrom_append _ _ _ _ 10 0 1 (allFrom_append _ _ _ _ 9 0 1 (allFrom_append _ _ _ _ 8 0 1 (allFrom_append _ _ _ _ 7 0 1 (allFrom_append _ _ _ _ 6 0 1 (allFrom_append _ _ _ _ 5 0 1 (allFrom_append _ _ _ _ 4 0 1 (allFrom_append _ _ _ _ 3 0 1 (allFrom_append _ _ _ _ 2 0 1 (allFrom_append _ _ _ _ 1 0 1 block_4_5_0 block_4_5_1) block_4_5_2) block_4_5_3) block_4_5_4) block_4_5_5) block_4_5_6) block_4_5_7) block_4_5_8) block_4_5_9) block_4_5_10) block_4_5_11) block_4_5_12) block_4_5_13) block_4_5_14) block_4_5_15) block_4_5_16) block_4_5_17) block_4_5_18) block_4_5_19) block_4_5_20) block_4_5_21) block_4_5_22) block_4_5_23) block_4_5_24)

/-- **The checks for four and five runners**, proved by the kernel pass. -/
theorem small_field_checks_holds : small_field_checks :=
  ⟨residue_check_3_2, residue_check_3_3, residue_check_3_7, residue_check_3_11, residue_check_3_13, residue_check_4_5⟩

end RNS.ResidueReduction

#print axioms RNS.ResidueReduction.small_field_checks_holds
