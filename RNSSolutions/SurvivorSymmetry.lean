/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.SurvivorSymmetry.Conclusions

/-!
# Proofs for SurvivorSymmetry

Imports claims only, never other nodes' proofs. `survivor_reflection` is
proved directly; `survivor_count_reflection` is proved from it as a step,
joined in `RNSSolutions/Assemble.lean`.
-/

namespace RNS.SurvivorSymmetry

/-- **Mirror symmetry**, proved. Every wheel divides the cycle length, so it divides a position
exactly when it divides the cycle length minus that position. -/
theorem survivor_reflection_holds : survivor_reflection := by
  -- Take the wheels and a position within one cycle.
  intro W k hk
  -- Every wheel divides the cycle length.
  have hcycle : ∀ q ∈ W, q ∣ W.prod id := fun q hq => Finset.dvd_prod_of_mem id hq
  -- So, wheel by wheel, dividing the reflection is the same as dividing the position.
  exact forall₂_congr fun q hq => not_congr (Nat.dvd_sub_iff_right hk (hcycle q hq)).symm

/-- **Mirror symmetry, counting form**, from the position-by-position form.
Split the cycle's survivors at `t`. Those up to `t` are the survivors up to
`t`. Those after `t` stop short of the cycle length itself (every wheel
divides it), and reflecting them in the cycle matches them one-for-one with
the survivors up to the cycle length minus `t` minus 1. -/
theorem survivor_count_reflection_step (hrefl : survivor_reflection) :
    survivor_count_reflection := by
  -- Take nonempty wheels and a point t before the end of the cycle.
  intro W t hW ht
  -- The cycle length itself is not a survivor (every wheel divides it).
  have hPns : ¬ ∀ q ∈ W, ¬ q ∣ W.prod id := by
    obtain ⟨q, hq⟩ := hW
    exact fun h => h q hq (Finset.dvd_prod_of_mem id hq)
  -- Split the cycle's survivors into those up to t and those after t.
  rw [← Finset.card_filter_add_card_filter_not (s := survivors_upto W (W.prod id))
    (fun k => k ≤ t)]
  -- Match the two parts with the two counts.
  congr 1
  -- Part 1: the cycle's survivors up to t are the survivors up to t.
  · congr 1
    ext k
    simp only [survivors_upto, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨⟨h1, by omega⟩, h3⟩, h2⟩
    · rintro ⟨⟨⟨h1, _⟩, h3⟩, h2⟩
      exact ⟨⟨h1, h2⟩, h3⟩
  -- Part 2: reflecting matches the survivors after t with the survivors up to (cycle − t − 1). Four
  -- checks.
  · apply Finset.card_nbij' (fun j => W.prod id - j) (fun k => W.prod id - k)
    -- A survivor up to cycle − t − 1 reflects to a survivor after t.
    · intro j hj
      simp only [Finset.mem_coe, survivors_upto, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := hj
      exact ⟨⟨⟨by omega, by omega⟩, (hrefl W j (by omega)).mp h3⟩, by omega⟩
    -- A survivor after t reflects to a survivor up to cycle − t − 1 ...
    · intro k hk
      simp only [Finset.mem_coe, survivors_upto, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hk
      -- ... (it is not the cycle length itself, which is not a survivor).
      have hkP : k ≠ W.prod id := by
        rintro rfl
        exact hPns h3
      exact ⟨⟨by omega, by omega⟩, (hrefl W k h2).mp h3⟩
    -- Reflecting twice gives back the position (both ways).
    · intro j hj
      simp only [Finset.mem_coe, survivors_upto, Finset.mem_filter, Finset.mem_Icc] at hj
      dsimp only
      omega
    · intro k hk
      simp only [Finset.mem_coe, survivors_upto, Finset.mem_filter, Finset.mem_Icc] at hk
      dsimp only
      omega

end RNS.SurvivorSymmetry

#print axioms RNS.SurvivorSymmetry.survivor_reflection_holds
#print axioms RNS.SurvivorSymmetry.survivor_count_reflection_step
