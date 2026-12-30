/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.GermainAuxiliary.Conclusions
import RNSNetwork.Nodes.SophieGermainPowers.Conclusions
import Mathlib.RingTheory.Int.Basic                               -- odd powers, primes in ℤ
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity  -- `pow_dvd_pow_iff_dvd`
import Mathlib.RingTheory.PrincipalIdealDomain                    -- `isCoprime_of_prime_dvd`
import Mathlib.Algebra.Ring.GeomSum                               -- `Commute.geom_sum₂_mul`
import Mathlib.Data.Nat.Prime.Int                                 -- `Nat.prime_iff_prime_int`
import Mathlib.FieldTheory.Finite.Basic                           -- remainders mod a prime form a field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime                               -- `norm_num` proving small numbers prime

/-!
# Proofs for GermainAuxiliary

Imports claims only, never other nodes' proofs. `auxiliary_blocks`,
`auxiliary_prime_theorem`, `fermat_first_case_of_auxiliary` and the two wheel
certificates rest on no other node; `sophie_germain_wheel_auxiliary` rests on
`SophieGermainPowers`; `three_powers_blocked` rests on the blocking step and
the Sophie Germain wheel; the two Fermat cases rest on
`fermat_first_case_of_auxiliary` and a certificate. The steps are joined in
`RNSSolutions/Assemble.lean`.

The proof of the general theorem is Sophie Germain's, with its two uses of
the wheel of size `2p + 1` replaced by the two auxiliary conditions:
"no neighbouring powers" makes the wheel block one of three `p`-th powers
that sum to 0, and "`p` is not a power position" is contradicted at the end,
where `p` is shown to sit at the `p`-th power of `α / c^(p-1)`.
-/

namespace RNS.GermainAuxiliary

/-- The cofactor of `y + z` in `y^p + z^p`, for odd `p`. -/
private def sum_cofactor (y z : Int) (p : Nat) : Int :=
  ∑ i ∈ Finset.range p, y ^ i * (-z) ^ (p - 1 - i)

/-- For odd `p`, `y^p + z^p = (y + z) · sum_cofactor`. -/
private theorem factor {p : Nat} (hodd : Odd p) (y z : Int) :
    (y + z) * sum_cofactor y z p = y ^ p + z ^ p := by
  -- The geometric-sum identity for y and −z, with (−z)^p = −z^p since p is odd.
  have h := (Commute.all y (-z)).geom_sum₂_mul p
  rw [hodd.neg_pow] at h
  unfold sum_cofactor
  linear_combination h

/-- Modulo `y + z`, the cofactor is `p · y^(p-1)`. -/
private theorem sum_cofactor_cong (y z : Int) (p : Nat) :
    y + z ∣ sum_cofactor y z p - (p : Int) * y ^ (p - 1) := by
  -- p · y^(p − 1) is the sum of the p terms y^i × y^(p − 1 − i) (Mathlib `geom_sum₂_self`);
  -- subtract term by term: y + z divides (−z)^k − y^k for every k.
  unfold sum_cofactor
  rw [← geom_sum₂_self y p, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  have hd : y + z ∣ (-z) ^ (p - 1 - i) - y ^ (p - 1 - i) := by
    have := sub_dvd_pow_sub_pow (-z) y (p - 1 - i)
    rwa [show -z - y = -(y + z) by ring, neg_dvd] at this
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right hd _

/-- If `y, z` are coprime and `p` does not divide `(y + z) · sum_cofactor`, the two
factors are coprime. -/
private theorem sum_cofactor_coprime {p : Nat} (hp : p.Prime) {y z : Int} (hyz : IsCoprime y z)
    (hnd : ¬ (p : Int) ∣ (y + z) * sum_cofactor y z p) : IsCoprime (y + z) (sum_cofactor y z p) := by
  -- Show every prime r dividing both is impossible; first, they are not both 0.
  apply isCoprime_of_prime_dvd
  · rintro ⟨h1, -⟩
    apply hnd
    rw [h1, zero_mul]
    exact dvd_zero _
  -- Take a prime r dividing both.
  · intro r hr h1 h2
    -- r divides p × y^(p − 1).
    have h3 : r ∣ (p : Int) * y ^ (p - 1) := by
      have := dvd_sub h2 (dvd_trans h1 (sum_cofactor_cong y z p))
      rwa [sub_sub_cancel] at this
    -- So r divides p or y.
    rcases hr.dvd_or_dvd h3 with h4 | h4
    -- If r divides p, then p divides y + z, contradicting the hypothesis.
    · have hra : r.natAbs ∣ p := by
        have := Int.natAbs_dvd_natAbs.mpr h4
        simpa using this
      have heq : r.natAbs = p :=
        (Nat.prime_dvd_prime_iff_eq (Int.prime_iff_natAbs_prime.mp hr) hp).mp hra
      have hpr : (p : Int) ∣ r := Int.natAbs_dvd_natAbs.mp (by simp [heq])
      exact hnd (dvd_mul_of_dvd_left (dvd_trans hpr h1) _)
    -- If r divides y, it divides z too, contradicting y, z coprime.
    · have hry : r ∣ y := hr.dvd_of_dvd_pow h4
      have hrz : r ∣ z := by
        have := dvd_sub h1 hry
        simpa using this
      exact hr.not_isUnit (hyz.isUnit_of_dvd' hry hrz)

/-- For coprime `y, z` with `y^p + z^p = w^p` and `p` not dividing `w`, both
`y + z` and the cofactor are `p`-th powers. -/
private theorem pair_powers {p : Nat} (hp : p.Prime) (hodd : Odd p) {y z w : Int}
    (hyz : IsCoprime y z) (hsum : y ^ p + z ^ p = w ^ p) (hpw : ¬ (p : Int) ∣ w) :
    (∃ a, y + z = a ^ p) ∧ ∃ e, sum_cofactor y z p = e ^ p := by
  -- p is prime as a whole number with signs.
  have hpZ : Prime (p : Int) := Nat.prime_iff_prime_int.mp hp
  -- y^p + z^p = (y + z) × cofactor = w^p.
  have hfac := factor hodd y z
  rw [hsum] at hfac
  -- p does not divide the product.
  have hnd : ¬ (p : Int) ∣ (y + z) * sum_cofactor y z p := by
    rw [hfac]
    intro hd
    exact hpw (hpZ.dvd_of_dvd_pow hd)
  -- Coprime factors of an odd p-th power are p-th powers.
  exact Int.eq_pow_of_mul_eq_pow_odd (sum_cofactor_coprime hp hyz hnd) hodd hfac

/-- A prime wheel size is not a unit. -/
private theorem wheel_not_unit {q : Nat} (hq : q.Prime) : ¬ IsUnit (q : Int) := by
  intro hu
  -- q is at least 2, so not ±1.
  have := hq.two_le
  rcases Int.isUnit_iff.mp hu with h1 | h1 <;> omega

/-- With no neighbouring powers on the wheel of size `q`, the wheel blocks one
of three numbers whose `p`-th powers sum to a blocked position. -/
private theorem blocked {p q : Nat} (hodd : Odd p) (hq : q.Prime)
    (hnn : no_neighbouring_powers p q) {x y z : Int} (hs : (q : Int) ∣ x ^ p + y ^ p + z ^ p) :
    (q : Int) ∣ x ∨ (q : Int) ∣ y ∨ (q : Int) ∣ z := by
  -- Positions on q form a field.
  have : Fact q.Prime := ⟨hq⟩
  -- Suppose q divides none of x, y, z; then none is 0 on the wheel.
  by_contra hnone
  have hx : (x : ZMod q) ≠ 0 :=
    fun h => hnone (Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd x q).mp h))
  have hy : (y : ZMod q) ≠ 0 :=
    fun h => hnone (Or.inr (Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd y q).mp h)))
  have hz : (z : ZMod q) ≠ 0 :=
    fun h => hnone (Or.inr (Or.inr ((ZMod.intCast_zmod_eq_zero_iff_dvd z q).mp h)))
  -- The p-th powers add to 0 on the wheel.
  have hs' : (x : ZMod q) ^ p + (y : ZMod q) ^ p + (z : ZMod q) ^ p = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hs
    push_cast at this
    exact this
  -- z^p is not 0,
  have hZ : (z : ZMod q) ^ p ≠ 0 := pow_ne_zero p hz
  -- and x^p = −(y^p + z^p).
  have hX : (x : ZMod q) ^ p = -((y : ZMod q) ^ p + (z : ZMod q) ^ p) := by
    linear_combination hs'
  -- Divide by z^p: (−x/z)^p and (y/z)^p are nonzero p-th powers that differ by 1, which the
  -- auxiliary wheel forbids.
  apply hnn (-(x : ZMod q) * (z : ZMod q)⁻¹) ((y : ZMod q) * (z : ZMod q)⁻¹)
    (mul_ne_zero (neg_ne_zero.mpr hx) (inv_ne_zero hz)) (mul_ne_zero hy (inv_ne_zero hz))
  rw [mul_pow, mul_pow, hodd.neg_pow, inv_pow, hX, neg_neg, add_mul, mul_inv_cancel₀ hZ,
    add_comm]

/-- A wheel that blocks `x` but neither `x` nor `w` together does not block a `p`-th root of
`x + w`. -/
private theorem not_dvd_root {p q : Nat} (hp : p.Prime) (hQ : ¬ IsUnit (q : Int)) {x w t : Int}
    (hqx : (q : Int) ∣ x) (hxw : IsCoprime x w) (ht : x + w = t ^ p) : ¬ (q : Int) ∣ t := by
  intro hd
  -- Otherwise q divides x + w, and so w, which x, w coprime forbids.
  have h1 : (q : Int) ∣ x + w := by
    rw [ht]
    exact dvd_pow hd hp.ne_zero
  have hw : (q : Int) ∣ w := by
    have := dvd_sub h1 hqx
    simpa using this
  exact hQ (hxw.isUnit_of_dvd' hqx hw)

/-- In a solution of `x^p + y^p + z^p = 0` with `x, y` coprime and `y` not 0, `y, z` are coprime:
a common prime would divide `x^p`, hence `x`. -/
private theorem coprime_next {p : Nat} (hp : p.Prime) {x y z : Int}
    (h : x ^ p + y ^ p + z ^ p = 0) (hxy : IsCoprime x y) (hy0 : y ≠ 0) : IsCoprime y z := by
  apply isCoprime_of_prime_dvd (fun hh => hy0 hh.1)
  intro r hr h1 h2
  have hrx : r ∣ x ^ p := by
    have : x ^ p = -(y ^ p + z ^ p) := by linear_combination h
    rw [this]
    exact dvd_neg.mpr (dvd_add (dvd_pow h1 hp.ne_zero) (dvd_pow h2 hp.ne_zero))
  exact hr.not_isUnit (hxy.isUnit_of_dvd' (hr.dvd_of_dvd_pow hrx) h1)

/-- The heart of the general proof, for pairwise coprime `x, y, z`, none
divisible by `p`, with the wheel of size `q` blocking `x`. -/
private theorem core {p q : Nat} (hp : p.Prime) (hodd : Odd p) (hq : q.Prime)
    (hnn : no_neighbouring_powers p q) (hnpos : p_not_power_position p q) {x y z : Int}
    (h : x ^ p + y ^ p + z ^ p = 0) (hxy : IsCoprime x y) (hyz : IsCoprime y z)
    (hzx : IsCoprime z x) (hnp : ¬ (p : Int) ∣ x * y * z) (hqx : (q : Int) ∣ x) : False := by
  have : Fact q.Prime := ⟨hq⟩
  -- p divides none of x, y, z.
  have hpx : ¬ (p : Int) ∣ x := fun hd => hnp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd y) z)
  have hpy : ¬ (p : Int) ∣ y := fun hd => hnp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd x) z)
  have hpz : ¬ (p : Int) ∣ z := fun hd => hnp (dvd_mul_of_dvd_right hd (x * y))
  -- q is not a unit.
  have hQ := wheel_not_unit hq
  -- Each pairwise sum is a p-th power (y + z = a^p, z + x = b^p, x + y = c^p), and the cofactor of
  -- y + z is α^p.
  obtain ⟨⟨a, ha⟩, ⟨α, hα⟩⟩ := pair_powers hp hodd hyz
    (show y ^ p + z ^ p = (-x) ^ p by rw [hodd.neg_pow]; linear_combination h)
    (fun hd => hpx (dvd_neg.mp hd))
  obtain ⟨⟨b, hb⟩, -⟩ := pair_powers hp hodd hzx
    (show z ^ p + x ^ p = (-y) ^ p by rw [hodd.neg_pow]; linear_combination h)
    (fun hd => hpy (dvd_neg.mp hd))
  obtain ⟨⟨c, hc⟩, -⟩ := pair_powers hp hodd hxy
    (show x ^ p + y ^ p = (-z) ^ p by rw [hodd.neg_pow]; linear_combination h)
    (fun hd => hpz (dvd_neg.mp hd))
  -- c^p + b^p + (−a)^p = 2x, which q divides.
  have hsum2 : c ^ p + b ^ p + (-a) ^ p = 2 * x := by
    rw [hodd.neg_pow, ← hc, ← hb, ← ha]
    ring
  have hQsum : (q : Int) ∣ c ^ p + b ^ p + (-a) ^ p := by
    rw [hsum2]
    exact dvd_mul_of_dvd_right hqx 2
  -- q does not divide c (else it would divide y, but x, y are coprime), nor b (else z).
  have hQc : ¬ (q : Int) ∣ c := not_dvd_root hp hQ hqx hxy hc
  have hQb : ¬ (q : Int) ∣ b := not_dvd_root hp hQ hqx hzx.symm (by rw [add_comm]; exact hb)
  -- So q divides a (blocking rule above),
  have hQa : (q : Int) ∣ a := by
    rcases blocked hodd hq hnn hQsum with h1 | h1 | h1
    · exact absurd h1 hQc
    · exact absurd h1 hQb
    · exact dvd_neg.mp h1
  -- and hence y + z.
  have hQyz : (q : Int) ∣ y + z := by
    rw [ha]
    exact dvd_pow hQa hp.ne_zero
  -- On the wheel, α^p = p × y^(p − 1) (the cofactor modulo y + z).
  have e1 : (α : ZMod q) ^ p = (p : ZMod q) * (y : ZMod q) ^ (p - 1) := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr (dvd_trans hQyz (sum_cofactor_cong y z p))
    rw [hα] at this
    push_cast at this
    exact sub_eq_zero.mp this
  -- On the wheel x = 0, so c^p = y.
  have e2 : (c : ZMod q) ^ p = (y : ZMod q) := by
    have hx0 : (x : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hqx
    have := congrArg (fun t : Int => (t : ZMod q)) hc
    push_cast at this
    rw [hx0, zero_add] at this
    exact this.symm
  -- c is not 0 on the wheel,
  have hc0 : (c : ZMod q) ≠ 0 := fun h0 => hQc ((ZMod.intCast_zmod_eq_zero_iff_dvd c q).mp h0)
  -- so neither is y.
  have hy0 : (y : ZMod q) ≠ 0 := by
    rw [← e2]
    exact pow_ne_zero p hc0
  -- `p` sits at the `p`-th power of `α / c^(p-1)`.
  apply hnpos ((α : ZMod q) * ((c : ZMod q) ^ (p - 1))⁻¹)
  rw [mul_pow, inv_pow, ← pow_mul, mul_comm (p - 1) p, pow_mul, e2, e1, mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hy0), mul_one]

/-- **Step.** A solution of `x^p + y^p + z^p = 0` with `p` dividing none of `x, y, z` gives a
pairwise coprime one with the same property: divide out the common factor. -/
private theorem primitive_solution {p : Nat} (hp : p.Prime) {x y z : Int}
    (h : x ^ p + y ^ p + z ^ p = 0) (hnp : ¬ (p : Int) ∣ x * y * z) :
    ∃ x' y' z' : Int, x' ^ p + y' ^ p + z' ^ p = 0 ∧ IsCoprime x' y' ∧ IsCoprime y' z' ∧
      IsCoprime z' x' ∧ ¬ (p : Int) ∣ x' * y' * z' := by
  -- x is not 0,
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hnp (by simp)
  -- nor is y.
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hnp (by simp)
  -- Divide out g = gcd(x, y): x = g x′, y = g y′ with x′, y′ coprime.
  obtain ⟨g, x', y', hg, hcop, rfl, rfl⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left y hx0)
  have hg0 : (g : Int) ≠ 0 := by exact_mod_cast hg.ne'
  rw [mul_pow, mul_pow] at h
  -- g divides z: g^p divides z^p.
  have hgz : (g : Int) ∣ z := by
    have : (g : Int) ^ p ∣ z ^ p := ⟨-(x' ^ p + y' ^ p), by linear_combination h⟩
    exact (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hp.ne_zero).mp this
  obtain ⟨z', rfl⟩ := hgz
  rw [mul_pow] at h
  -- Cancel g^p: x′^p + y′^p + z′^p = 0.
  have h' : x' ^ p + y' ^ p + z' ^ p = 0 := by
    have : (g : Int) ^ p * (x' ^ p + y' ^ p + z' ^ p) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd ((pow_eq_zero_iff hp.ne_zero).mp h0) hg0
    · exact h0
  -- x′ and y′ are coprime, neither 0,
  have hxy : IsCoprime x' y' := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hx0' : x' ≠ 0 := by
    rintro rfl
    exact hx0 (by simp)
  have hy0' : y' ≠ 0 := by
    rintro rfl
    exact hy0 (by simp)
  -- so y′, z′ are coprime, and z′, x′ the same way.
  have hyz : IsCoprime y' z' := coprime_next hp h' hxy hy0'
  have hzx : IsCoprime z' x' :=
    (coprime_next hp (by linear_combination h') hxy.symm hx0').symm
  -- p divides none of x′, y′, z′.
  refine ⟨x', y', z', h', hxy, hyz, hzx, fun hd => hnp ?_⟩
  have := Dvd.dvd.mul_right hd ((g : Int) ^ 3)
  rwa [show x' * y' * z' * (g : Int) ^ 3 = x' * g * (y' * g) * (g * z') by ring] at this

/-- The claim `auxiliary_blocks`. -/
theorem auxiliary_blocks_holds : auxiliary_blocks := by
  intro p q hp2 ⟨hp, hq, hnn, _⟩ x y z hs
  exact blocked (hp.eq_two_or_odd'.resolve_left hp2) hq hnn hs

/-- **Key.**

**Germain's general theorem**, proved. -/
theorem auxiliary_prime_theorem_holds : auxiliary_prime_theorem := by
  -- Take a prime p with auxiliary prime q, and a solution.
  intro p q ⟨hp, hq, hnn, hnpos⟩ x y z h
  rcases hp.eq_two_or_odd' with rfl | hodd
  -- p = 2: a sum of three squares is 0 only when all three are 0.
  · have hx : x ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    rw [(pow_eq_zero_iff two_ne_zero).mp hx]
    simp
  -- p odd: suppose p divides none of x, y, z, and pass to a pairwise coprime solution.
  by_contra hnp
  obtain ⟨x', y', z', h', hxy, hyz, hzx, hnp'⟩ := primitive_solution hp h hnp
  -- q divides the sum (it is 0), so it divides one of them; apply the core with that one in front.
  have hQsum : (q : Int) ∣ x' ^ p + y' ^ p + z' ^ p := by
    rw [h']
    exact dvd_zero _
  rcases blocked hodd hq hnn hQsum with hq1 | hq1 | hq1
  · exact core hp hodd hq hnn hnpos h' hxy hyz hzx hnp' hq1
  · exact core hp hodd hq hnn hnpos (by linear_combination h') hyz hzx hxy
      (by rwa [show y' * z' * x' = x' * y' * z' by ring]) hq1
  · exact core hp hodd hq hnn hnpos (by linear_combination h') hzx hxy hyz
      (by rwa [show z' * x' * y' = x' * y' * z' by ring]) hq1

/-- The claim `fermat_first_case_of_auxiliary`: Germain's theorem applied to `x, y, -z`. -/
theorem fermat_first_case_of_auxiliary_holds : fermat_first_case_of_auxiliary := by
  intro p q hp2 haux x y z h
  -- p is odd, so (−z)^p = −z^p and x^p + y^p + (−z)^p = 0.
  have hodd : Odd p := haux.1.eq_two_or_odd'.resolve_left hp2
  have hp := auxiliary_prime_theorem_holds p q haux x y (-z)
    (by rw [hodd.neg_pow]; linear_combination h)
  -- p divides x × y × (−z), hence x × y × z.
  rwa [show x * y * -z = -(x * y * z) by ring, dvd_neg] at hp

/-- **Routine.**

On the wheel of size `2p + 1`, `p` sits at none of 0, 1, -1. -/
private theorem p_position {p : Nat} (hp : p.Prime) [Fact (2 * p + 1).Prime] :
    (p : ZMod (2 * p + 1)) ≠ 0 ∧ (p : ZMod (2 * p + 1)) ≠ 1 ∧ (p : ZMod (2 * p + 1)) ≠ -1 := by
  -- p is at least 2.
  have h2 := hp.two_le
  refine ⟨fun h0 => ?_, fun h1 => ?_, fun h1 => ?_⟩
  -- p = 0 would make 2p + 1 divide p. Impossible.
  · rw [ZMod.natCast_eq_zero_iff] at h0
    have := Nat.le_of_dvd hp.pos h0
    omega
  -- p = 1 would make 2p + 1 divide p − 1. Impossible.
  · have h3 : ((p - 1 : Nat) : ZMod (2 * p + 1)) = 0 := by
      rw [Nat.cast_sub hp.one_le, h1, Nat.cast_one, sub_self]
    rw [ZMod.natCast_eq_zero_iff] at h3
    have := Nat.le_of_dvd (by omega) h3
    omega
  -- p = −1 would make 2p + 1 divide p + 1. Impossible.
  · have h3 : ((p + 1 : Nat) : ZMod (2 * p + 1)) = 0 := by
      push_cast
      rw [h1]
      ring
    rw [ZMod.natCast_eq_zero_iff] at h3
    have := Nat.le_of_dvd (by omega) h3
    omega

/-- **Sophie Germain primes give auxiliary primes**, from the three positions
of `p`-th powers on the wheel of size `2p + 1`. -/
theorem sophie_germain_wheel_auxiliary_step
    (hpos : RNS.SophieGermainPowers.pth_power_positions) : sophie_germain_wheel_auxiliary := by
  -- Take a Sophie Germain prime p.
  intro p hp hq
  have : Fact (2 * p + 1).Prime := ⟨hq⟩
  -- Every p-th power on the wheel is 0, 1 or −1 (SophieGermainPowers).
  have hpos' : ∀ a : ZMod (2 * p + 1), a ^ p = 0 ∨ a ^ p = 1 ∨ a ^ p = -1 := by
    intro a
    have := hpos p hp hq (ZMod.cast a : Int)
    simpa [ZMod.intCast_zmod_cast] using this
  -- 3 is not 0 on the wheel (2p + 1 ≥ 5).
  have h2 := hp.two_le
  have h3 : (3 : ZMod (2 * p + 1)) ≠ 0 := by
    intro h
    have h' : ((3 : Nat) : ZMod (2 * p + 1)) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  -- It is prime, and two conditions remain.
  refine ⟨hp, hq, ?_, ?_⟩
  -- No neighbouring nonzero p-th powers: each is ±1, and two of them differ by 0 or ±2, never 1
  -- (since 3 ≠ 0 rules out −2 = 1).
  · intro a b ha hb hab
    have unit_pos : ∀ t : ZMod (2 * p + 1), t ≠ 0 → t ^ p = 1 ∨ t ^ p = -1 := by
      intro t ht
      rcases hpos' t with h0 | e | e
      · exact absurd ((pow_eq_zero_iff hp.ne_zero).mp h0) ht
      · exact Or.inl e
      · exact Or.inr e
    rcases unit_pos a ha with ea | ea <;> rcases unit_pos b hb with eb | eb <;>
      rw [ea, eb] at hab <;>
      first
        | exact one_ne_zero (by linear_combination hab)
        | exact one_ne_zero (by linear_combination -hab)
        | exact h3 (by linear_combination -hab)
  -- p is not a p-th power: p sits at none of 0, ±1 (lemma above).
  · intro a ha
    obtain ⟨n0, n1, nm1⟩ := p_position hp
    rcases hpos' a with e | e | e <;> rw [ha] at e
    · exact n0 e
    · exact n1 e
    · exact nm1 e

/-- The claim `auxiliary_seven`.

**The wheel of size 29 is auxiliary for 7**, by checking the wheel. -/
theorem auxiliary_seven_holds : auxiliary_seven :=
  -- 7 and 29 are prime; the two wheel conditions are checked by the kernel over all 29 positions.
  ⟨by norm_num, by norm_num, by unfold no_neighbouring_powers; decide +kernel,
    by unfold p_not_power_position; decide +kernel⟩

/-- The claim `auxiliary_thirteen`.

**The wheel of size 53 is auxiliary for 13**, by checking the wheel. -/
theorem auxiliary_thirteen_holds : auxiliary_thirteen :=
  -- 13 and 53 are prime; the two wheel conditions are checked by the kernel over all 53 positions.
  ⟨by norm_num, by norm_num, by unfold no_neighbouring_powers; decide +kernel,
    by unfold p_not_power_position; decide +kernel⟩

/-- **Fermat's first case for 7**, from Fermat's first case for an auxiliary prime and the wheel
of size 29. -/
theorem fermat_first_case_seven_step (hferm : fermat_first_case_of_auxiliary)
    (hcert : auxiliary_seven) : fermat_first_case_seven := by
  intro x y z h
  exact_mod_cast hferm 7 29 (by norm_num) hcert x y z h

/-- **Fermat's first case for 13**, from Fermat's first case for an auxiliary prime and the wheel
of size 53. -/
theorem fermat_first_case_thirteen_step (hferm : fermat_first_case_of_auxiliary)
    (hcert : auxiliary_thirteen) : fermat_first_case_thirteen := by
  intro x y z h
  exact_mod_cast hferm 13 53 (by norm_num) hcert x y z h

/-- **Three p-th powers: the wheel blocks one**, from the blocking step and the wheel of size
`2p + 1` being auxiliary; for `p = 2` the wheel of size 5 is checked directly. -/
theorem three_powers_blocked_step (hblk : auxiliary_blocks)
    (haux : sophie_germain_wheel_auxiliary) : three_powers_blocked := by
  intro p hp hq x y z hs
  rcases hp.eq_two_or_odd' with rfl | hodd
  -- p = 2: on the wheel of size 5 the nonzero squares sit at 1 and 4; no three of them add to 0.
  · norm_num at hs ⊢
    have key : ∀ a b c : ZMod 5, a ^ 2 + b ^ 2 + c ^ 2 = 0 → a = 0 ∨ b = 0 ∨ c = 0 := by decide
    have hs' := (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ 2 + y ^ 2 + z ^ 2) 5).mpr
      (by exact_mod_cast hs)
    push_cast at hs'
    rcases key _ _ _ hs' with h | h | h
    · exact Or.inl (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd x 5).mp h)
    · exact Or.inr (Or.inl (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd y 5).mp h))
    · exact Or.inr (Or.inr (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd z 5).mp h))
  -- p odd: the wheel is auxiliary, and an auxiliary wheel blocks one of the three.
  · have hp2 : p ≠ 2 := by
      rintro rfl
      exact Nat.not_odd_iff_even.mpr even_two hodd
    exact hblk p (2 * p + 1) hp2 (haux p hp hq) x y z hs

end RNS.GermainAuxiliary

#print axioms RNS.GermainAuxiliary.auxiliary_prime_theorem_holds
#print axioms RNS.GermainAuxiliary.sophie_germain_wheel_auxiliary_step
#print axioms RNS.GermainAuxiliary.auxiliary_seven_holds
#print axioms RNS.GermainAuxiliary.auxiliary_thirteen_holds
#print axioms RNS.GermainAuxiliary.fermat_first_case_seven_step
#print axioms RNS.GermainAuxiliary.fermat_first_case_thirteen_step
#print axioms RNS.GermainAuxiliary.auxiliary_blocks_holds
#print axioms RNS.GermainAuxiliary.fermat_first_case_of_auxiliary_holds
#print axioms RNS.GermainAuxiliary.three_powers_blocked_step
