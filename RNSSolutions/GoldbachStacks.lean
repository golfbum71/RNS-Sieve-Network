/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.Data.Nat.Prime.Basic      -- `Nat.Prime.even_iff`, `Nat.Prime.odd_of_ne_two`
import Mathlib.Data.Nat.Prime.Infinite   -- `Nat.exists_infinite_primes`
import Mathlib.Data.Nat.Find             -- `Nat.findGreatest`
import Mathlib.Tactic.NormNum.Prime      -- `norm_num` proving small numbers prime
import Mathlib.Algebra.Field.ZMod        -- remainders modulo a prime form a field
import Mathlib.Data.Finset.Card          -- `Finset.exists_mem_notMem_of_card_lt_card`
import Mathlib.NumberTheory.Bertrand     -- `Nat.exists_prime_lt_and_le_two_mul`
import RNSNetwork.Nodes.GoldbachStacks.Conclusions
import RNSNetwork.Nodes.CRT.Conclusions   -- `crt_map_bijective`, taken as a hypothesis
import RNSNetwork.Nodes.Wheel6.Conclusions -- `prime_gt_three_is_candidate`, taken as a hypothesis

/-!
# Proofs for GoldbachStacks

Status: built clean on GitHub, standard axioms only (2026-11-23; layers 2026-12-04; rails, reach and combs 2026-12-06).

Proves the four equivalences of `RNS.GoldbachStacks`. None rests on another
node. The frontier form uses the infinitude of primes (a stack at least as
tall as any target) and the tallest stack below it (`Nat.findGreatest`).
-/

namespace RNS.GoldbachStacks

/-- The claim `goldbach_iff_odd_goldbach`. -/
theorem goldbach_iff_odd_goldbach_holds : goldbach_iff_odd_goldbach := by
  unfold goldbach_iff_odd_goldbach goldbach odd_goldbach
  -- Two directions.
  constructor
  -- Given Goldbach, take an even n ≥ 6 written as p + q.
  · intro hg n hn he
    obtain ⟨p, q, hp, hq, hpq⟩ := hg n (by omega) he
    obtain ⟨r, hr⟩ := he
    -- p is not 2 (otherwise q = n − 2 would be even and prime, so 2, making n = 4).
    have hp2 : p ≠ 2 := by
      rintro rfl
      have hqe : Even q := ⟨r - 1, by omega⟩
      have := hq.even_iff.1 hqe
      omega
    -- Likewise q is not 2.
    have hq2 : q ≠ 2 := by
      rintro rfl
      have hpe : Even p := ⟨r - 1, by omega⟩
      have := hp.even_iff.1 hpe
      omega
    -- So both are odd primes.
    exact ⟨p, q, hp, hq, hp.odd_of_ne_two hp2, hq.odd_of_ne_two hq2, hpq⟩
  -- Conversely, take an even n > 2.
  · intro ho n hn he
    -- n = 4 is 2 + 2.
    by_cases h4 : n = 4
    · subst h4
      exact ⟨2, 2, Nat.prime_two, Nat.prime_two, rfl⟩
    -- Otherwise n ≥ 6, and the odd version applies.
    · have h6 : 6 ≤ n := by
        obtain ⟨r, hr⟩ := he
        omega
      obtain ⟨p, q, hp, hq, -, -, hpq⟩ := ho n h6 he
      exact ⟨p, q, hp, hq, hpq⟩

/-- The claim `no_gap_iff_odd_goldbach`. -/
theorem no_gap_iff_odd_goldbach_holds : no_gap_iff_odd_goldbach := by
  unfold no_gap_iff_odd_goldbach no_gap odd_goldbach built is_stack
  -- Two directions.
  constructor
  -- Building every target gives the odd Goldbach statement: the even number 2r is built from
  -- heights a, b with primes 2a + 1 and 2b + 1.
  · intro hb n hn he
    obtain ⟨r, hr⟩ := he
    obtain ⟨a, b, ⟨-, ha⟩, ⟨-, hb'⟩, hab⟩ := hb (r - 1) (by omega)
    exact ⟨2 * a + 1, 2 * b + 1, ha, hb', ⟨a, rfl⟩, ⟨b, rfl⟩, by omega⟩
  -- Conversely, the even number 2T + 2 is a sum of two odd primes 2a + 1 and 2b + 1,
  · intro ho T hT
    obtain ⟨p, q, hp, hq, ⟨a, rfl⟩, ⟨b, rfl⟩, hpq⟩ :=
      ho (2 * T + 2) (by omega) ⟨T + 1, by omega⟩
    -- with a and b at least 1 (1 is not prime),
    have ha : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with h | h
      · subst h
        exact absurd hp (by norm_num)
      · exact h
    have hb : 1 ≤ b := by
      rcases Nat.eq_zero_or_pos b with h | h
      · subst h
        exact absurd hq (by norm_num)
      · exact h
    -- and a + b = T.
    exact ⟨a, b, ⟨ha, hp⟩, ⟨hb, hq⟩, by omega⟩

/-- The claim `frontier_ahead_iff_no_gap`. -/
theorem frontier_ahead_iff_no_gap_holds : frontier_ahead_iff_no_gap := by
  classical
  unfold frontier_ahead_iff_no_gap frontier_ahead no_gap built
  -- Two directions.
  constructor
  · intro hf T hT
    -- a stack at least as tall as the target
    -- A prime p above 2T + 3 exists; it is odd,
    obtain ⟨p, hpT, hp⟩ := Nat.exists_infinite_primes (2 * T + 3)
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    -- so it is the stack of height p / 2,
    set h' := p / 2 with hh'
    have hs' : is_stack h' := by
      unfold is_stack
      refine ⟨by omega, ?_⟩
      rw [show 2 * h' + 1 = p by omega]
      exact hp
    -- which is at least T.
    have hTh' : T ≤ h' := by omega
    -- The height 1 is a stack (3 is prime).
    have h1 : is_stack 1 := by
      unfold is_stack
      norm_num
    -- the tallest stack below it
    set h := Nat.findGreatest is_stack (h' - 1) with hh
    -- That is a stack,
    have hs : is_stack h := Nat.findGreatest_spec (m := 1) (by omega) h1
    -- below p / 2,
    have hlt : h < h' := by
      have := Nat.findGreatest_le (P := is_stack) (h' - 1)
      omega
    -- with no stack strictly between.
    have hgap : ∀ m, h < m → m < h' → ¬ is_stack m := fun m hm1 hm2 =>
      Nat.findGreatest_is_greatest hm1 (by omega)
    -- The frontier being ahead gives two stacks building T.
    obtain ⟨a, b, ha, hb, -, -, hab⟩ := hf h h' hs hs' hlt hgap T hT hTh'
    exact ⟨a, b, ha, hb, hab⟩
  -- Conversely, with no gaps, every target T up to the next stack h′ is built by stacks,
  · intro hn h h' hs hs' hlt hgap T hT hTh'
    obtain ⟨a, b, ha, hb, hab⟩ := hn T hT
    -- both at least 1,
    have ha1 : 1 ≤ a := by
      unfold is_stack at ha
      exact ha.1
    have hb1 : 1 ≤ b := by
      unfold is_stack at hb
      exact hb.1
    -- and both at most h (no stacks between h and h′).
    have ha' : a ≤ h := by
      by_contra hc
      exact hgap a (by omega) (by omega) ha
    have hb' : b ≤ h := by
      by_contra hc
      exact hgap b (by omega) (by omega) hb
    exact ⟨a, b, ha, hb, ha', hb', hab⟩

/-- The claim `frontier_ahead_iff_goldbach`: chain the three equivalences above. -/
theorem frontier_ahead_iff_goldbach_holds : frontier_ahead_iff_goldbach := by
  have h1 := frontier_ahead_iff_no_gap_holds
  have h2 := no_gap_iff_odd_goldbach_holds
  have h3 := goldbach_iff_odd_goldbach_holds
  unfold frontier_ahead_iff_no_gap at h1
  unfold no_gap_iff_odd_goldbach at h2
  unfold goldbach_iff_odd_goldbach at h3
  unfold frontier_ahead_iff_goldbach
  exact h1.trans (h2.trans h3.symm)

end RNS.GoldbachStacks

#print axioms RNS.GoldbachStacks.goldbach_iff_odd_goldbach_holds
#print axioms RNS.GoldbachStacks.no_gap_iff_odd_goldbach_holds
#print axioms RNS.GoldbachStacks.frontier_ahead_iff_no_gap_holds
#print axioms RNS.GoldbachStacks.frontier_ahead_iff_goldbach_holds

/-! ## The wheels never force a gap (added 2026-11-23, built clean, standard axioms) -/

namespace RNS.GoldbachStacks

/-- The claim `stack_mod_three`. -/
theorem stack_mod_three_holds : stack_mod_three := by
  unfold stack_mod_three is_stack
  -- Take a stack of height h ≥ 2 with h leaving remainder 1.
  intro h ⟨_, hp⟩ h2 h1
  -- Then 3 divides 2h + 1,
  have h3 : 3 ∣ 2 * h + 1 := by omega
  -- so 2h + 1 = 3 (it is prime), making h = 1. Contradiction.
  rcases hp.eq_one_or_self_of_dvd 3 h3 with h' | h'
  · omega
  · omega

/-- The claim `wheel_no_gap`. -/
theorem wheel_no_gap_holds : wheel_no_gap := by
  unfold wheel_no_gap
  -- Take a prime wheel q and a target r.
  intro q hq r
  -- The wheel 2 is checked directly.
  by_cases hq2 : q = 2
  · subst hq2
    revert r
    decide
  -- Otherwise positions on q form a field,
  · classical
    have : Fact q.Prime := ⟨hq⟩
    have : NeZero q := ⟨hq.ne_zero⟩
    -- q is at least 3,
    have h3 : 3 ≤ q := by
      have := hq.two_le
      omega
    -- and 2 is not 0 on q.
    have h2 : (2 : ZMod q) ≠ 0 := by
      intro h
      have h' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at h'
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h')
    -- the one height whose stack the wheel of size `q` removes
    set c : ZMod q := -(2 : ZMod q)⁻¹ with hc
    -- Any bad height (2x + 1 = 0) equals c = −1/2.
    have hbad : ∀ x : ZMod q, 2 * x + 1 = 0 → x = c := by
      intro x hx
      calc x = (2 : ZMod q)⁻¹ * (2 * x) := by
              rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul]
        _ = (2 : ZMod q)⁻¹ * (2 * x + 1) - (2 : ZMod q)⁻¹ := by ring
        _ = c := by rw [hx, hc]; ring
    -- at most two heights are bad for the pair, and the wheel has at least three
    have hcard : ({c, r - c} : Finset (ZMod q)).card < (Finset.univ : Finset (ZMod q)).card := by
      rw [Finset.card_univ, ZMod.card]
      have := Finset.card_insert_le c ({r - c} : Finset (ZMod q))
      rw [Finset.card_singleton] at this
      omega
    -- Pick a height a outside {c, r − c}.
    obtain ⟨a, -, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    -- Use a and r − a.
    refine ⟨a, r - a, ?_, ?_, by ring⟩
    -- a is not bad (it is not c);
    · intro h
      exact ha (by rw [hbad a h]; simp)
    -- r − a is not bad (otherwise a = r − c).
    · intro h
      have hra := hbad (r - a) h
      exact ha (by rw [show a = r - c by rw [← hra]; ring]; simp)

end RNS.GoldbachStacks

#print axioms RNS.GoldbachStacks.stack_mod_three_holds
#print axioms RNS.GoldbachStacks.wheel_no_gap_holds

/-! ## All the wheels of a cycle at once (added 2026-11-23, built clean, standard axioms)

Rests on `CRT`: its claim that the combined cycle matches the individual
wheels exactly is taken as the hypothesis `hcrt`. -/

namespace RNS.GoldbachStacks

/-- The claim `wheels_no_gap`, from the Chinese Remainder Theorem (`CRT.crt_map_bijective`). -/
theorem wheels_no_gap_step (hcrt : RNS.CRT.crt_map_bijective) : wheels_no_gap := by
  unfold wheels_no_gap
  -- Take a limit and a target r on the combined cycle.
  intro limit r
  -- The single-wheel version.
  have hw := wheel_no_gap_holds
  unfold wheel_no_gap at hw
  -- Every active wheel is prime.
  have hq : ∀ q : active_primes limit, (q : ℕ).Prime := by
    intro q
    have h := q.2
    unfold active_primes at h
    exact (Finset.mem_filter.mp h).2
  -- a good pair on each wheel separately
  choose f g hf using fun q : active_primes limit => hw q (hq q) (crt_map limit r q)
  -- one position of the combined cycle with the chosen first height on every wheel
  obtain ⟨a, ha⟩ := (hcrt limit).2 f
  -- Use a and r − a.
  refine ⟨a, r - a, fun q => ⟨?_, ?_⟩, by ring⟩
  -- a's stack survives every wheel by choice.
  · rw [ha]
    exact (hf q).1
  -- On each wheel, r − a sits at r − f = g, whose stack survives too.
  · have hsub : crt_map limit (r - a) q = crt_map limit r q - crt_map limit a q := by
      simp only [crt_map, map_sub]
    have hg : crt_map limit r q - f q = g q := by
      rw [← (hf q).2.2]
      ring
    rw [hsub, ha, hg]
    exact (hf q).2.1

end RNS.GoldbachStacks

#print axioms RNS.GoldbachStacks.wheels_no_gap_step

/-! ## The open part, stated exactly (added 2026-11-23, built clean, standard axioms)

Only the equivalences are proved; `window_no_gap` itself is open. -/

namespace RNS.GoldbachStacks

/-- The claim `window_no_gap_iff_no_gap`. -/
theorem window_no_gap_iff_no_gap_holds : window_no_gap_iff_no_gap := by
  unfold window_no_gap_iff_no_gap window_no_gap no_gap built is_stack
  -- Two directions.
  constructor
  -- From the window statement:
  · intro hw T hT
    obtain ⟨a, b, ha, hb, hab, hp⟩ := hw T hT
    -- surviving every wheel up to the square root makes the stack a prime
    have key : ∀ x, 1 ≤ x → x ≤ T →
        (∀ p, p.Prime → p * p ≤ 2 * T + 1 → p ∣ 2 * x + 1 → p = 2 * x + 1) →
        (2 * x + 1).Prime := by
      intro x hx hxT hx'
      -- otherwise its smallest prime factor has square at most 2T + 1,
      by_contra hnp
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < 2 * x + 1) hnp
      have hmp := Nat.minFac_prime (by omega : 2 * x + 1 ≠ 1)
      have hle : Nat.minFac (2 * x + 1) * Nat.minFac (2 * x + 1) ≤ 2 * T + 1 :=
        calc Nat.minFac (2 * x + 1) * Nat.minFac (2 * x + 1)
            = Nat.minFac (2 * x + 1) ^ 2 := (pow_two _).symm
          _ ≤ 2 * x + 1 := hsq
          _ ≤ 2 * T + 1 := by omega
      -- and so equals 2x + 1, which would then be prime. Contradiction.
      have heq := hx' _ hmp hle (Nat.minFac_dvd _)
      rw [heq] at hmp
      exact hnp hmp
    -- So both heights are stacks.
    exact ⟨a, b,
      ⟨ha, key a ha (by omega) fun p hp1 hp2 hd => (hp p hp1 hp2).1 hd⟩,
      ⟨hb, key b hb (by omega) fun p hp1 hp2 hd => (hp p hp1 hp2).2 hd⟩, hab⟩
  -- Conversely, two stacks building T survive every wheel (a prime's only prime factor is itself).
  · intro hn T hT
    obtain ⟨a, b, ⟨ha, hpa⟩, ⟨hb, hpb⟩, hab⟩ := hn T hT
    refine ⟨a, b, ha, hb, hab, fun p hp _ => ⟨fun hd => ?_, fun hd => ?_⟩⟩
    · rcases hpa.eq_one_or_self_of_dvd p hd with h | h
      · exact absurd h hp.one_lt.ne'
      · exact h
    · rcases hpb.eq_one_or_self_of_dvd p hd with h | h
      · exact absurd h hp.one_lt.ne'
      · exact h

/-- The claim `window_no_gap_iff_goldbach`: chain the equivalences. -/
theorem window_no_gap_iff_goldbach_holds : window_no_gap_iff_goldbach := by
  have h1 := window_no_gap_iff_no_gap_holds
  have h2 := no_gap_iff_odd_goldbach_holds
  have h3 := goldbach_iff_odd_goldbach_holds
  unfold window_no_gap_iff_no_gap at h1
  unfold no_gap_iff_odd_goldbach at h2
  unfold goldbach_iff_odd_goldbach at h3
  unfold window_no_gap_iff_goldbach
  exact h1.trans (h2.trans h3.symm)

end RNS.GoldbachStacks

#print axioms RNS.GoldbachStacks.window_no_gap_iff_no_gap_holds
#print axioms RNS.GoldbachStacks.window_no_gap_iff_goldbach_holds

/-! ## Layers (added 2026-12-04, built clean, standard axioms)

None of these rests on another node. `window_has_stack` uses Bertrand's
postulate from Mathlib (`Nat.exists_prime_lt_and_le_two_mul`). Only the
equivalences with the cover are proved; `layers_cover` itself is open. -/

namespace RNS.GoldbachStacks

/-- The claim `layer_span`. -/
theorem layer_span_holds : layer_span := by
  unfold layer_span layer is_stack
  -- A target of the layer is h + b with 1 ≤ b ≤ h.
  rintro h T ⟨b, ⟨hb1, -⟩, hbh, rfl⟩
  omega

/-- The claim `window_has_stack` (Bertrand's postulate). -/
theorem window_has_stack_holds : window_has_stack := by
  unfold window_has_stack is_stack
  intro T hT
  -- Bertrand: a prime p with T < p ≤ 2T.
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul T (by omega)
  -- p is odd (it is above 2),
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  -- so it is the stack of height p / 2,
  have hp' : 2 * (p / 2) + 1 = p := by omega
  -- which lies between half of T and T − 1.
  refine ⟨p / 2, ⟨by omega, ?_⟩, by omega, by omega⟩
  rw [hp']
  exact hp

/-- The claim `layer_shift`. -/
theorem layer_shift_holds : layer_shift := by
  unfold layer_shift layer
  -- A target h + b of the earlier layer slides to h′ + b, which is in the later layer.
  rintro h h' T hhh ⟨b, hb, hbh, rfl⟩
  exact ⟨b, hb, by omega, by omega⟩

/-- The claim `layer_next`. -/
theorem layer_next_holds : layer_next := by
  unfold layer_next layer
  -- Take consecutive stacks h < h′ and a target h′ + b of the later layer.
  rintro h h' - - hlt hgap T ⟨b, hb, hbh, rfl⟩
  -- Two cases on b.
  rcases Nat.lt_or_ge b h' with hb' | hb'
  -- b < h′: then b ≤ h (no stack between), so the target slides back to h + b in the earlier layer.
  · right
    have hbh2 : b ≤ h := by
      by_contra hc
      exact hgap b (by omega) hb' hb
    exact ⟨by omega, b, hb, hbh2, by omega⟩
  -- b = h′: the target is the new mark 2h′.
  · left
    omega

/-- The claim `layers_cover_iff_no_gap`. -/
theorem layers_cover_iff_no_gap_holds : layers_cover_iff_no_gap := by
  unfold layers_cover_iff_no_gap layers_cover no_gap built layer
  -- Two directions.
  constructor
  -- A covering layer gives two stacks building the target.
  · intro hc T hT
    obtain ⟨h, hh, b, hb, -, hsum⟩ := hc T hT
    exact ⟨h, b, hh, hb, hsum⟩
  -- Two stacks building the target lie in the layer of the taller one.
  · intro hn T hT
    obtain ⟨a, b, ha, hb, hab⟩ := hn T hT
    rcases le_total b a with hba | hab'
    · exact ⟨a, ha, b, hb, hba, hab⟩
    · exact ⟨b, hb, a, ha, hab', by omega⟩

/-- The claim `layers_cover_iff_goldbach`: chain the equivalences. -/
theorem layers_cover_iff_goldbach_holds : layers_cover_iff_goldbach := by
  have h1 := layers_cover_iff_no_gap_holds
  have h2 := no_gap_iff_odd_goldbach_holds
  have h3 := goldbach_iff_odd_goldbach_holds
  unfold layers_cover_iff_no_gap at h1
  unfold no_gap_iff_odd_goldbach at h2
  unfold goldbach_iff_odd_goldbach at h3
  unfold layers_cover_iff_goldbach
  exact h1.trans (h2.trans h3.symm)

end RNS.GoldbachStacks

#print axioms RNS.GoldbachStacks.layer_span_holds
#print axioms RNS.GoldbachStacks.window_has_stack_holds
#print axioms RNS.GoldbachStacks.layer_shift_holds
#print axioms RNS.GoldbachStacks.layer_next_holds
#print axioms RNS.GoldbachStacks.layers_cover_iff_no_gap_holds
#print axioms RNS.GoldbachStacks.layers_cover_iff_goldbach_holds

/-! ## Rails, reach and combs (added 2026-12-06, built clean, standard axioms)

`rail_rule` and `distance_rule` rest on `Wheel6.prime_gt_three_is_candidate`
(every prime above 3 is on the 6n±1 rails), taken as a named hypothesis and
plugged in by `RNSSolutions/Assemble.lean`. The reach and comb rules rest on
nothing. -/

namespace RNS.GoldbachStacks

/-- **Routine.**

A prime from 5 on leaves remainder 1 or 5 on division by 6, from `Wheel6`. -/
theorem mod_six_of_wheel6 (h_w6 : RNS.Wheel6.prime_gt_three_is_candidate)
    {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : p % 6 = 1 ∨ p % 6 = 5 := by
  -- Wheel6 says remainder 1 or 5.
  have hc := h_w6 p hp (by omega)
  unfold is_candidate at hc
  simp only [Bool.or_eq_true, beq_iff_eq] at hc
  exact hc

/-- The claim `rail_rule`, from Wheel6. -/
theorem rail_rule_step (h_w6 : RNS.Wheel6.prime_gt_three_is_candidate) :
    rail_rule := by
  unfold rail_rule
  intro p q N hp hq h5p h5q hsum
  -- Both primes leave remainder 1 or 5 on division by 6,
  have a := mod_six_of_wheel6 h_w6 hp h5p
  have b := mod_six_of_wheel6 h_w6 hq h5q
  -- and the sum 2N fixes which combination according to N's remainder on 3.
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega

/-- The claim `distance_rule`, from Wheel6. -/
theorem distance_rule_step (h_w6 : RNS.Wheel6.prime_gt_three_is_candidate) :
    distance_rule := by
  unfold distance_rule
  intro N k hkN h5 hlo hhi
  -- N − k and N + k both leave remainder 1 or 5 on division by 6,
  have a := mod_six_of_wheel6 h_w6 hlo h5
  have b := mod_six_of_wheel6 h_w6 hhi (by omega)
  -- and their difference 2k fixes k's remainder on 3 according to N's.
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> omega

/-- The claim `reach_is_gap_sum`. -/
theorem reach_is_gap_sum_holds : reach_is_gap_sum := by
  unfold reach_is_gap_sum
  intro a l
  -- Build up the list.
  induction l generalizing a with
  -- Empty list: the start is the last number.
  | nil =>
    intro _
    simp [gapsFrom, lastFrom]
  -- One more step: the gap to b plus the reach from b.
  | cons b t ih =>
    intro h
    simp only [risingFrom] at h
    have hb := ih b h.2
    simp only [gapsFrom, lastFrom]
    omega

/-- The claim `combs_coincide_iff`. -/
theorem combs_coincide_iff_holds : combs_coincide_iff := by
  unfold combs_coincide_iff
  intro w T
  -- Two directions.
  constructor
  -- If the combs agree, apply it at x = 0: w divides T − 0 = T.
  · intro h
    have h0 := (h 0 (Nat.zero_le T)).mp (Nat.dvd_zero w)
    simpa using h0
  -- If w divides T, then w divides x exactly when it divides T − x.
  · intro hT x hx
    exact (Nat.dvd_sub_iff_right hx hT).symm

/-- The claim `combs_apart`. -/
theorem combs_apart_holds : combs_apart := by
  unfold combs_apart
  -- Suppose w divided both x and T − x.
  intro w T x hT hx hwx hwy
  apply hT
  -- Then it divides x + (T − x) = T. Contradiction.
  have hsum : w ∣ x + (T - x) := (Nat.dvd_add_right hwx).mpr hwy
  have e : x + (T - x) = T := by omega
  rwa [e] at hsum

end RNS.GoldbachStacks

#print axioms RNS.GoldbachStacks.rail_rule_step
#print axioms RNS.GoldbachStacks.distance_rule_step
#print axioms RNS.GoldbachStacks.reach_is_gap_sum_holds
#print axioms RNS.GoldbachStacks.combs_coincide_iff_holds
#print axioms RNS.GoldbachStacks.combs_apart_holds
