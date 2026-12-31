/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSSolutions.Wheel6
import RNSSolutions.CRT
import RNSSolutions.SquareRootShield
import RNSSolutions.Admissibility
import RNSSolutions.SurvivorCount
import RNSSolutions.SingularSeries
import RNSSolutions.TwinConstant
import RNSSolutions.Pruning
import RNSSolutions.WheelOrder
import RNSSolutions.ShieldCertificates
import RNSSolutions.Infinitude
import RNSSolutions.ColumnStructure
import RNSSolutions.DirichletColumns
import RNSSolutions.HardyLittlewood
import RNSSolutions.HensleyRichards
import RNSSolutions.LinearForms
import RNSSolutions.GapConjectures
import RNSSolutions.SophieGermainWheel
import RNSSolutions.GapTracks
import RNSSolutions.UniformSubdivision
import RNSSolutions.BuchstabIdentity
import RNSSolutions.LehmerSplit
import RNSSolutions.Sawtooth
import RNSSolutions.SurvivorSymmetry
import RNSSolutions.SpreadBounds
import RNSSolutions.TwinShare
import RNSSolutions.LehmerExcess
import RNSSolutions.ShareBounds
import RNSSolutions.BlockingRuns
import RNSSolutions.SophieGermainPowers
import RNSSolutions.SophieGermainTheorem
import RNSSolutions.GermainAuxiliary
import RNSSolutions.BonseCeiling
import RNSSolutions.Schatunowsky
import RNSSolutions.GermainCriterion
import RNSSolutions.HurwitzZetaZero
import RNSSolutions.FortunateCeiling
import RNSSolutions.BrunPureSieve
import RNSSolutions.BrunTwinCount
import RNSSolutions.BrunTruncation
import RNSSolutions.BrunTwinBound
import RNSSolutions.MertensSecond
import RNSSolutions.BrunAnalytic
import RNSSolutions.BrunTheorem
import RNSSolutions.RandomRotation
import RNSSolutions.PolyaCutoff
import RNSSolutions.MertensThird
import RNSSolutions.ShareAsymptotics
import RNSSolutions.GapConstant
import RNSSolutions.SmallWheelSurvivors
import RNSSolutions.RailBrunTitchmarsh
import RNSSolutions.BrunHooley
import RNSSolutions.SelbergBound
import RNSSolutions.SelbergTwinRails
import RNSSolutions.GapPairs
import RNSSolutions.BrocardPrediction
import RNSSolutions.Schnirelmann
import RNSSolutions.PatternReciprocals
import RNSSolutions.PatternUpperBound
import RNSSolutions.BadWheels
import RNSSolutions.GermainReciprocals
import RNSSolutions.UnitSquares24
import RNSSolutions.BrocardWindowLength
import RNSSolutions.HasseCurve
import RNSSolutions.QuadraticCharSum
import RNSSolutions.BirchTateRational
import RNSSolutions.SmallDivisorPulse
import RNSSolutions.TeamShift
import RNSSolutions.ResidueReduction
import RNSSolutions.FieldSizeTimes
import RNSSolutions.TightFromBlockedRun
import RNSSolutions.GoldbachStacks
import RNSSolutions.CollatzHub
import RNSSolutions.TerrasStoppingTime
import RNSSolutions.SmallCycles
import RNSSolutions.CollatzLaws
import RNSSolutions.BrocardPhases
import RNSSolutions.DiscrepancyBound
import RNSSolutions.TwinSquareWindow
import RNSSolutions.PigeonholeWheel
import RNSSolutions.TwinLift
import RNSSolutions.AlmostPrimeWindow
import RNSSolutions.ChenWeights
import RNSSolutions.BrunSharp
import RNSSolutions.ErdosSmallGaps
import RNSSolutions.PrimeNumberTheorem
import RNSSolutions.BandSmoothCount
import RNSSolutions.SmoothNumbers
import RNSSolutions.ErdosRankin
import RNSSolutions.ErdosRankinBound
import RNSSolutions.ThreeKindTimes
import RNSSolutions.ModulusLift

/-!
# Assembling the network

Every proof file under `RNSSolutions/` imports claims only. A conclusion that
rests on another node is proved there as a `…_step`, taking that node's
claim as a named hypothesis: one Lean-checked arrow of the graph each.

This file is where the arrows are joined up. Each theorem below plugs
finished proofs into a step's hypotheses, giving the conclusion outright.
Each is one line, because all the mathematics is already in the step and in
the upstream proof.
-/

/-- `CRT` → `SurvivorCount` (twin pattern). -/
theorem RNS.SurvivorCount.twin_survivor_count_holds : RNS.SurvivorCount.twin_survivor_count :=
  RNS.SurvivorCount.twin_survivor_count_step RNS.CRT.crt_map_bijective_holds

/-- `CRT` → `SurvivorCount` (any pattern). -/
theorem RNS.SurvivorCount.general_survivor_count_holds :
    RNS.SurvivorCount.general_survivor_count :=
  RNS.SurvivorCount.general_survivor_count_step RNS.CRT.crt_map_bijective_holds

/-- `SurvivorCount` → `SingularSeries` (local density). -/
theorem RNS.SingularSeries.local_density_factorization_holds :
    RNS.SingularSeries.local_density_factorization :=
  RNS.SingularSeries.local_density_factorization_step
    RNS.SurvivorCount.general_survivor_count_holds

/-- `SingularSeries` → `TwinConstant`. -/
theorem RNS.TwinConstant.twin_prime_constant_eq_classical_holds :
    RNS.TwinConstant.twin_prime_constant_eq_classical :=
  RNS.TwinConstant.twin_prime_constant_eq_classical_step
    RNS.SingularSeries.factor_multipliable_holds

/-- `SurvivorCount` → `Pruning`. -/
theorem RNS.Pruning.card_wheel_survivors_gen_ap_offsets_holds :
    RNS.Pruning.card_wheel_survivors_gen_ap_offsets :=
  RNS.Pruning.card_wheel_survivors_gen_ap_offsets_step RNS.SurvivorCount.general_survivor_count_holds

/-- `SquareRootShield` → `ShieldCertificates`. -/
theorem RNS.ShieldCertificates.prime_of_shield_cover_holds : RNS.ShieldCertificates.prime_of_shield_cover :=
  RNS.ShieldCertificates.prime_of_shield_cover_step RNS.SquareRootShield.square_root_shield_holds

/-- `SquareRootShield` → `ShieldCertificates`. -/
theorem RNS.ShieldCertificates.family_prime_of_shield_cover_holds : RNS.ShieldCertificates.family_prime_of_shield_cover :=
  RNS.ShieldCertificates.family_prime_of_shield_cover_step RNS.SquareRootShield.square_root_shield_holds

/-- `SquareRootShield` → `ShieldCertificates`. -/
theorem RNS.ShieldCertificates.forward_ap_prime_of_active_shield_holds : RNS.ShieldCertificates.forward_ap_prime_of_active_shield :=
  RNS.ShieldCertificates.forward_ap_prime_of_active_shield_step RNS.SquareRootShield.square_root_shield_holds

/-- `SquareRootShield` → `ShieldCertificates`. -/
theorem RNS.ShieldCertificates.backward_ap_prime_of_active_shield_holds : RNS.ShieldCertificates.backward_ap_prime_of_active_shield :=
  RNS.ShieldCertificates.backward_ap_prime_of_active_shield_step RNS.SquareRootShield.square_root_shield_holds

/-- `SquareRootShield` → `ShieldCertificates`. -/
theorem RNS.ShieldCertificates.tuple_prime_of_active_shield_holds : RNS.ShieldCertificates.tuple_prime_of_active_shield :=
  RNS.ShieldCertificates.tuple_prime_of_active_shield_step RNS.SquareRootShield.square_root_shield_holds

/-- `SquareRootShield` → `ShieldCertificates`. -/
theorem RNS.ShieldCertificates.window_prime_iff_holds : RNS.ShieldCertificates.window_prime_iff :=
  RNS.ShieldCertificates.window_prime_iff_step RNS.SquareRootShield.square_root_shield_holds

/-- `SquareRootShield` → `ShieldCertificates`. -/
theorem RNS.ShieldCertificates.window_twin_iff_holds : RNS.ShieldCertificates.window_twin_iff :=
  RNS.ShieldCertificates.window_twin_iff_step RNS.SquareRootShield.square_root_shield_holds

/-- `Admissibility` → `ShieldCertificates`: Lagrange–Waring for actual prime runs, from the
pattern criterion. -/
theorem RNS.ShieldCertificates.ap_prime_run_forces_divisibility_holds :
    RNS.ShieldCertificates.ap_prime_run_forces_divisibility :=
  RNS.ShieldCertificates.ap_prime_run_forces_divisibility_step
    RNS.Admissibility.ap_offsets_admissible_iff_holds

/-- `Admissibility` → `ShieldCertificates`: Lagrange–Waring for backward prime runs. -/
theorem RNS.ShieldCertificates.backward_ap_prime_run_forces_divisibility_holds :
    RNS.ShieldCertificates.backward_ap_prime_run_forces_divisibility :=
  RNS.ShieldCertificates.backward_ap_prime_run_forces_divisibility_step
    RNS.Admissibility.ap_offsets_admissible_iff_holds

/-- `Wheel6` → `ColumnStructure`. -/
theorem RNS.ColumnStructure.col_minus_has_minus_prime_factor_holds : RNS.ColumnStructure.col_minus_has_minus_prime_factor :=
  RNS.ColumnStructure.col_minus_has_minus_prime_factor_step RNS.Wheel6.prime_gt_three_is_candidate_holds

/-- `Wheel6` → `ColumnStructure`. -/
theorem RNS.ColumnStructure.col_minus_composite_has_proper_minus_factor_holds : RNS.ColumnStructure.col_minus_composite_has_proper_minus_factor :=
  RNS.ColumnStructure.col_minus_composite_has_proper_minus_factor_step RNS.Wheel6.prime_gt_three_is_candidate_holds

/-- `SingularSeries`, `Admissibility` → `HardyLittlewood`. -/
theorem RNS.HardyLittlewood.infinite_twin_primes_of_hardy_littlewood_conjecture_holds : RNS.HardyLittlewood.infinite_twin_primes_of_hardy_littlewood_conjecture :=
  RNS.HardyLittlewood.infinite_twin_primes_of_hardy_littlewood_conjecture_step RNS.SingularSeries.hardy_littlewood_constant_pos_holds RNS.Admissibility.zero_two_admissible_holds

/-- `Wheel6` → `SophieGermainWheel`. -/
theorem RNS.SophieGermainWheel.sophie_germain_mod_six_holds : RNS.SophieGermainWheel.sophie_germain_mod_six :=
  RNS.SophieGermainWheel.sophie_germain_mod_six_step RNS.Wheel6.prime_gt_three_is_candidate_holds

/-- `WheelOrder` → `SophieGermainWheel`. -/
theorem RNS.SophieGermainWheel.sophie_germain_last_digit_holds : RNS.SophieGermainWheel.sophie_germain_last_digit :=
  RNS.SophieGermainWheel.sophie_germain_last_digit_step RNS.WheelOrder.prime_gt_five_digit_ok_holds

/-- `Wheel6` → `GapTracks`. -/
theorem RNS.GapTracks.twin_prime_mod_six_holds : RNS.GapTracks.twin_prime_mod_six :=
  RNS.GapTracks.twin_prime_mod_six_step RNS.Wheel6.prime_gt_three_is_candidate_holds

/-- `Wheel6` → `GapTracks`. -/
theorem RNS.GapTracks.cousin_prime_mod_six_holds : RNS.GapTracks.cousin_prime_mod_six :=
  RNS.GapTracks.cousin_prime_mod_six_step RNS.Wheel6.prime_gt_three_is_candidate_holds

/-- `Wheel6` → `GapTracks`. -/
theorem RNS.GapTracks.prime_gap_forbidden_four_from_six_minus_one_holds : RNS.GapTracks.prime_gap_forbidden_four_from_six_minus_one :=
  RNS.GapTracks.prime_gap_forbidden_four_from_six_minus_one_step RNS.Wheel6.prime_gt_three_is_candidate_holds

/-- `Wheel6` → `GapTracks`. -/
theorem RNS.GapTracks.prime_gap_forbidden_two_from_six_plus_one_holds : RNS.GapTracks.prime_gap_forbidden_two_from_six_plus_one :=
  RNS.GapTracks.prime_gap_forbidden_two_from_six_plus_one_step RNS.Wheel6.prime_gt_three_is_candidate_holds

#print axioms RNS.SurvivorCount.twin_survivor_count_holds
#print axioms RNS.SurvivorCount.general_survivor_count_holds
#print axioms RNS.SingularSeries.local_density_factorization_holds
#print axioms RNS.TwinConstant.twin_prime_constant_eq_classical_holds
#print axioms RNS.Pruning.card_wheel_survivors_gen_ap_offsets_holds
#print axioms RNS.ShieldCertificates.prime_of_shield_cover_holds
#print axioms RNS.ShieldCertificates.family_prime_of_shield_cover_holds
#print axioms RNS.ShieldCertificates.forward_ap_prime_of_active_shield_holds
#print axioms RNS.ShieldCertificates.backward_ap_prime_of_active_shield_holds
#print axioms RNS.ShieldCertificates.tuple_prime_of_active_shield_holds
#print axioms RNS.ShieldCertificates.window_prime_iff_holds
#print axioms RNS.ShieldCertificates.window_twin_iff_holds
#print axioms RNS.ShieldCertificates.ap_prime_run_forces_divisibility_holds
#print axioms RNS.ShieldCertificates.backward_ap_prime_run_forces_divisibility_holds
#print axioms RNS.ColumnStructure.col_minus_has_minus_prime_factor_holds
#print axioms RNS.ColumnStructure.col_minus_composite_has_proper_minus_factor_holds
#print axioms RNS.HardyLittlewood.infinite_twin_primes_of_hardy_littlewood_conjecture_holds
#print axioms RNS.SophieGermainWheel.sophie_germain_mod_six_holds
#print axioms RNS.SophieGermainWheel.sophie_germain_last_digit_holds
#print axioms RNS.GapTracks.twin_prime_mod_six_holds
#print axioms RNS.GapTracks.cousin_prime_mod_six_holds
#print axioms RNS.GapTracks.prime_gap_forbidden_four_from_six_minus_one_holds
#print axioms RNS.GapTracks.prime_gap_forbidden_two_from_six_plus_one_holds


/-- `BuchstabIdentity` → `UniformSubdivision`: Meissel's identity gives the uniform subdivision. -/
theorem RNS.UniformSubdivision.uniform_subdivision_holds :
    RNS.UniformSubdivision.uniform_subdivision :=
  RNS.UniformSubdivision.uniform_subdivision_step RNS.BuchstabIdentity.legendre_phi_recurrence_holds

#print axioms RNS.UniformSubdivision.uniform_subdivision_holds

/-- `UniformSubdivision`, `BuchstabIdentity` → `LehmerSplit` (whole count). -/
theorem RNS.LehmerSplit.lehmer_even_split_holds : RNS.LehmerSplit.lehmer_even_split :=
  RNS.LehmerSplit.lehmer_even_split_step RNS.UniformSubdivision.frozen_wheels_repeat_holds
    RNS.BuchstabIdentity.legendre_phi_recurrence_holds

/-- `UniformSubdivision` → `LehmerSplit` (each column). -/
theorem RNS.LehmerSplit.lehmer_even_split_column_holds :
    RNS.LehmerSplit.lehmer_even_split_column :=
  RNS.LehmerSplit.lehmer_even_split_column_step
    RNS.UniformSubdivision.column_frozen_repeat_holds
    RNS.UniformSubdivision.column_one_wheel_removed_holds

#print axioms RNS.LehmerSplit.lehmer_even_split_holds
#print axioms RNS.LehmerSplit.lehmer_even_split_column_holds

/-- `BuchstabIdentity` → `Sawtooth`: Legendre's count is the weighted identity with weights 1. -/
theorem RNS.Sawtooth.legendre_count_holds : RNS.Sawtooth.legendre_count :=
  RNS.Sawtooth.legendre_count_step RNS.BuchstabIdentity.weighted_legendre_holds

/-- `Sawtooth`: the sawtooth identity from Legendre's count. -/
theorem RNS.Sawtooth.sawtooth_identity_holds : RNS.Sawtooth.sawtooth_identity :=
  RNS.Sawtooth.sawtooth_identity_step RNS.Sawtooth.legendre_count_holds

/-- `Sawtooth`: the even split read off the remainders. -/
theorem RNS.Sawtooth.even_split_iff_remainders_cancel_holds :
    RNS.Sawtooth.even_split_iff_remainders_cancel :=
  RNS.Sawtooth.even_split_iff_remainders_cancel_step RNS.Sawtooth.sawtooth_identity_holds

/-- `BuchstabIdentity` → `Sawtooth`: the column count, weight 1 on one column. -/
theorem RNS.Sawtooth.column_legendre_count_holds : RNS.Sawtooth.column_legendre_count :=
  RNS.Sawtooth.column_legendre_count_step RNS.BuchstabIdentity.weighted_legendre_holds

#print axioms RNS.Sawtooth.legendre_count_holds
#print axioms RNS.Sawtooth.sawtooth_identity_holds
#print axioms RNS.Sawtooth.even_split_iff_remainders_cancel_holds
#print axioms RNS.Sawtooth.column_legendre_count_holds

/-- `Sawtooth` → `SpreadBounds`. -/
theorem RNS.SpreadBounds.interval_spread_bound_holds : RNS.SpreadBounds.interval_spread_bound :=
  RNS.SpreadBounds.interval_spread_bound_step RNS.Sawtooth.legendre_count_holds

#print axioms RNS.SpreadBounds.interval_spread_bound_holds

/-- `SurvivorCount` → `TwinShare`. -/
theorem RNS.TwinShare.twin_share_eq_prod_holds : RNS.TwinShare.twin_share_eq_prod :=
  RNS.TwinShare.twin_share_eq_prod_step RNS.SurvivorCount.twin_survivor_count_holds
    RNS.SurvivorCount.general_survivor_count_holds

#print axioms RNS.TwinShare.twin_share_eq_prod_holds

/-- `Sawtooth` → `SpreadBounds` (columns). -/
theorem RNS.SpreadBounds.column_imbalance_bound_holds :
    RNS.SpreadBounds.column_imbalance_bound :=
  RNS.SpreadBounds.column_imbalance_bound_step RNS.Sawtooth.column_legendre_count_holds

#print axioms RNS.SpreadBounds.column_imbalance_bound_holds

/-- `Sawtooth` → `LehmerExcess`. -/
theorem RNS.LehmerExcess.lehmer_excess_closed_form_holds :
    RNS.LehmerExcess.lehmer_excess_closed_form :=
  RNS.LehmerExcess.lehmer_excess_closed_form_step RNS.Sawtooth.sawtooth_identity_holds

#print axioms RNS.LehmerExcess.lehmer_excess_closed_form_holds

/-- `SurvivorCount` → `ShareBounds` (plain share). -/
theorem RNS.ShareBounds.survivor_share_le_inv_log_holds : RNS.ShareBounds.survivor_share_le_inv_log :=
  RNS.ShareBounds.survivor_share_le_inv_log_step RNS.SurvivorCount.general_survivor_count_holds

/-- `SurvivorCount` → `ShareBounds` (twin share). -/
theorem RNS.ShareBounds.twin_share_le_two_inv_log_sq_holds :
    RNS.ShareBounds.twin_share_le_two_inv_log_sq :=
  RNS.ShareBounds.twin_share_le_two_inv_log_sq_step RNS.SurvivorCount.twin_survivor_count_holds
    RNS.SurvivorCount.general_survivor_count_holds

#print axioms RNS.ShareBounds.survivor_share_le_inv_log_holds
#print axioms RNS.ShareBounds.twin_share_le_two_inv_log_sq_holds

/-- `CRT` → `BlockingRuns` (settings are shifts). -/
theorem RNS.BlockingRuns.blocked_run_is_shift_holds : RNS.BlockingRuns.blocked_run_is_shift :=
  RNS.BlockingRuns.blocked_run_is_shift_step RNS.CRT.crt_map_bijective_holds

/-- `BlockingRuns`: the longest blocked run, from settings being shifts. -/
theorem RNS.BlockingRuns.exists_blocked_run_iff_exists_survivor_gap_ge_holds :
    RNS.BlockingRuns.exists_blocked_run_iff_exists_survivor_gap_ge :=
  RNS.BlockingRuns.exists_blocked_run_iff_exists_survivor_gap_ge_step
    RNS.BlockingRuns.blocked_run_is_shift_holds

#print axioms RNS.BlockingRuns.blocked_run_is_shift_holds
#print axioms RNS.BlockingRuns.exists_blocked_run_iff_exists_survivor_gap_ge_holds

/-- `SophieGermainPowers` → `GermainAuxiliary` (Sophie Germain wheels are auxiliary). -/
theorem RNS.GermainAuxiliary.sophie_germain_wheel_auxiliary_holds :
    RNS.GermainAuxiliary.sophie_germain_wheel_auxiliary :=
  RNS.GermainAuxiliary.sophie_germain_wheel_auxiliary_step
    RNS.SophieGermainPowers.pth_power_positions_holds

/-- `GermainAuxiliary`: Fermat's first case for 7, from the wheel of size 29. -/
theorem RNS.GermainAuxiliary.fermat_first_case_seven_holds :
    RNS.GermainAuxiliary.fermat_first_case_seven :=
  RNS.GermainAuxiliary.fermat_first_case_seven_step
    RNS.GermainAuxiliary.fermat_first_case_of_auxiliary_holds RNS.GermainAuxiliary.auxiliary_seven_holds

/-- `GermainAuxiliary`: Fermat's first case for 13, from the wheel of size 53. -/
theorem RNS.GermainAuxiliary.fermat_first_case_thirteen_holds :
    RNS.GermainAuxiliary.fermat_first_case_thirteen :=
  RNS.GermainAuxiliary.fermat_first_case_thirteen_step
    RNS.GermainAuxiliary.fermat_first_case_of_auxiliary_holds
    RNS.GermainAuxiliary.auxiliary_thirteen_holds

#print axioms RNS.GermainAuxiliary.sophie_germain_wheel_auxiliary_holds
#print axioms RNS.GermainAuxiliary.fermat_first_case_seven_holds
/-- `GermainAuxiliary`: the wheel of size 2p + 1 blocks one of three, from the blocking step and the
Sophie Germain wheel. -/
theorem RNS.GermainAuxiliary.three_powers_blocked_holds :
    RNS.GermainAuxiliary.three_powers_blocked :=
  RNS.GermainAuxiliary.three_powers_blocked_step RNS.GermainAuxiliary.auxiliary_blocks_holds
    RNS.GermainAuxiliary.sophie_germain_wheel_auxiliary_holds

#print axioms RNS.GermainAuxiliary.fermat_first_case_thirteen_holds
#print axioms RNS.GermainAuxiliary.three_powers_blocked_holds

/-- `GermainAuxiliary` → `SophieGermainTheorem`. -/
theorem RNS.SophieGermainTheorem.sophie_germain_theorem_holds :
    RNS.SophieGermainTheorem.sophie_germain_theorem :=
  RNS.SophieGermainTheorem.sophie_germain_theorem_step
    RNS.GermainAuxiliary.auxiliary_prime_theorem_holds
    RNS.GermainAuxiliary.sophie_germain_wheel_auxiliary_holds

/-- `GermainAuxiliary` → `SophieGermainTheorem`: Fermat's first case for Sophie Germain primes. -/
theorem RNS.SophieGermainTheorem.fermat_first_case_holds :
    RNS.SophieGermainTheorem.fermat_first_case :=
  RNS.SophieGermainTheorem.fermat_first_case_step
    RNS.GermainAuxiliary.fermat_first_case_of_auxiliary_holds
    RNS.GermainAuxiliary.sophie_germain_wheel_auxiliary_holds

#print axioms RNS.SophieGermainTheorem.sophie_germain_theorem_holds
#print axioms RNS.SophieGermainTheorem.fermat_first_case_holds

/-- `SurvivorSymmetry`: the counting form of the mirror, from the position form. -/
theorem RNS.SurvivorSymmetry.survivor_count_reflection_holds :
    RNS.SurvivorSymmetry.survivor_count_reflection :=
  RNS.SurvivorSymmetry.survivor_count_reflection_step
    RNS.SurvivorSymmetry.survivor_reflection_holds

#print axioms RNS.SurvivorSymmetry.survivor_count_reflection_holds

/-- `BonseCeiling` → `Schatunowsky`: 30 is the largest number whose survivors are all prime. -/
theorem RNS.Schatunowsky.schatunowsky_bound_holds : RNS.Schatunowsky.schatunowsky_bound :=
  RNS.Schatunowsky.schatunowsky_bound_step RNS.BonseCeiling.ceiling_inside_cycle_holds

#print axioms RNS.Schatunowsky.schatunowsky_bound_holds

/-- `Sawtooth` → `GermainCriterion`: the two-wheel even split, sufficient direction. -/
theorem RNS.GermainCriterion.two_wheel_split_of_remainders_holds :
    RNS.GermainCriterion.two_wheel_split_of_remainders :=
  RNS.GermainCriterion.two_wheel_split_of_remainders_step
    RNS.Sawtooth.even_split_iff_remainders_cancel_holds

#print axioms RNS.GermainCriterion.two_wheel_split_of_remainders_holds

/-- `HurwitzZetaZero` → `GermainCriterion`: the weighted residue sum of an odd primitive character is not zero. -/
theorem RNS.GermainCriterion.odd_primitive_weighted_sum_ne_zero_holds :
    RNS.GermainCriterion.odd_primitive_weighted_sum_ne_zero :=
  RNS.GermainCriterion.odd_primitive_weighted_sum_ne_zero_step
    RNS.HurwitzZetaZero.hurwitz_zeta_at_zero_holds

/-- `HurwitzZetaZero` → `GermainCriterion`: the weighted residue sum is a value of the L-function at 0. -/
theorem RNS.GermainCriterion.weighted_sum_eq_LFunction_zero_holds :
    RNS.GermainCriterion.weighted_sum_eq_LFunction_zero :=
  RNS.GermainCriterion.weighted_sum_eq_LFunction_zero_step
    RNS.HurwitzZetaZero.hurwitz_zeta_at_zero_holds

/-- `HurwitzZetaZero` → `GermainCriterion`: Germain's (3.2). -/
theorem RNS.GermainCriterion.odd_weighted_sum_ne_zero_iff_holds :
    RNS.GermainCriterion.odd_weighted_sum_ne_zero_iff :=
  RNS.GermainCriterion.odd_weighted_sum_ne_zero_iff_step
    RNS.HurwitzZetaZero.hurwitz_zeta_at_zero_holds

/-- `HurwitzZetaZero` → `GermainCriterion`: Germain's Proposition 3.1. -/
theorem RNS.GermainCriterion.coprime_split_iff_characters_holds :
    RNS.GermainCriterion.coprime_split_iff_characters :=
  RNS.GermainCriterion.coprime_split_iff_characters_step
    RNS.HurwitzZetaZero.hurwitz_zeta_at_zero_holds

/-- `HurwitzZetaZero` → `GermainCriterion`: Germain's Corollary 3.2. -/
theorem RNS.GermainCriterion.all_residues_split_iff_wheels_holds :
    RNS.GermainCriterion.all_residues_split_iff_wheels :=
  RNS.GermainCriterion.all_residues_split_iff_wheels_step
    RNS.HurwitzZetaZero.hurwitz_zeta_at_zero_holds

/-- `Sawtooth` and `HurwitzZetaZero` → `GermainCriterion`: Germain's Theorem 1.1. -/
theorem RNS.GermainCriterion.germain_theorem_holds :
    RNS.GermainCriterion.germain_theorem :=
  RNS.GermainCriterion.germain_theorem_step
    RNS.Sawtooth.even_split_iff_remainders_cancel_holds
    RNS.HurwitzZetaZero.hurwitz_zeta_at_zero_holds

/-- `Sawtooth` and `HurwitzZetaZero` → `GermainCriterion`: Erdős's conjecture on Lehmer's even split. -/
theorem RNS.GermainCriterion.two_wheel_remainders_of_split_holds :
    RNS.GermainCriterion.two_wheel_remainders_of_split :=
  RNS.GermainCriterion.two_wheel_remainders_of_split_step
    RNS.Sawtooth.even_split_iff_remainders_cancel_holds
    RNS.HurwitzZetaZero.hurwitz_zeta_at_zero_holds

/-- `Sawtooth` and `HurwitzZetaZero` → `GermainCriterion`: Germain's Corollary 1.4. -/
theorem RNS.GermainCriterion.two_wheel_split_iff_holds :
    RNS.GermainCriterion.two_wheel_split_iff :=
  RNS.GermainCriterion.two_wheel_split_iff_step
    RNS.Sawtooth.even_split_iff_remainders_cancel_holds
    RNS.HurwitzZetaZero.hurwitz_zeta_at_zero_holds

#print axioms RNS.GermainCriterion.odd_primitive_weighted_sum_ne_zero_holds
#print axioms RNS.GermainCriterion.weighted_sum_eq_LFunction_zero_holds
#print axioms RNS.GermainCriterion.odd_weighted_sum_ne_zero_iff_holds
#print axioms RNS.GermainCriterion.coprime_split_iff_characters_holds
#print axioms RNS.GermainCriterion.all_residues_split_iff_wheels_holds
#print axioms RNS.GermainCriterion.germain_theorem_holds
#print axioms RNS.GermainCriterion.two_wheel_remainders_of_split_holds
#print axioms RNS.GermainCriterion.two_wheel_split_iff_holds

/-- `ShieldCertificates` → `FortunateCeiling`: below the ceiling, a shift that lands on a prime is prime. -/
theorem RNS.FortunateCeiling.shift_prime_below_ceiling_holds :
    RNS.FortunateCeiling.shift_prime_below_ceiling :=
  RNS.FortunateCeiling.shift_prime_below_ceiling_step RNS.ShieldCertificates.window_prime_iff_holds

/-- `ShieldCertificates` → `FortunateCeiling`: a Fortunate number below the ceiling is prime. -/
theorem RNS.FortunateCeiling.fortunate_prime_below_ceiling_holds :
    RNS.FortunateCeiling.fortunate_prime_below_ceiling :=
  RNS.FortunateCeiling.fortunate_prime_below_ceiling_step RNS.ShieldCertificates.window_prime_iff_holds

/-- `ShieldCertificates` → `FortunateCeiling`: Fortune's conjecture from the ceiling. -/
theorem RNS.FortunateCeiling.fortune_of_ceiling_holds : RNS.FortunateCeiling.fortune_of_ceiling :=
  RNS.FortunateCeiling.fortune_of_ceiling_step RNS.ShieldCertificates.window_prime_iff_holds

#print axioms RNS.FortunateCeiling.shift_prime_below_ceiling_holds
#print axioms RNS.FortunateCeiling.fortunate_prime_below_ceiling_holds
#print axioms RNS.FortunateCeiling.fortune_of_ceiling_holds

/-- `PatternUpperBound` → `BrunTwinCount`: the multiples count for the forms m and m + c. -/
theorem RNS.BrunTwinCount.shift_multiples_count_holds : RNS.BrunTwinCount.shift_multiples_count :=
  RNS.BrunTwinCount.shift_multiples_count_step RNS.PatternUpperBound.pattern_multiples_count_holds

#print axioms RNS.BrunTwinCount.shift_multiples_count_holds

/-- `BrunPureSieve`, `BrunTwinCount`, `BrunTruncation` → `BrunTwinBound`: Brun's twin bound with
its error terms. -/
theorem RNS.BrunTwinBound.twin_sifted_bound_holds : RNS.BrunTwinBound.twin_sifted_bound :=
  RNS.BrunTwinBound.twin_sifted_bound_step RNS.BrunPureSieve.bonferroni_even_fn_holds
    RNS.BrunTwinCount.shift_multiples_count_holds RNS.BrunTruncation.truncation_error_holds

#print axioms RNS.BrunTwinBound.twin_sifted_bound_holds

/-- `SurvivorCount`, `ShareBounds` → `BrunAnalytic`: the twin product for the wheels below `L`. -/
theorem RNS.BrunAnalytic.twin_product_bound_holds : RNS.BrunAnalytic.twin_product_bound :=
  RNS.BrunAnalytic.twin_product_bound_step RNS.SurvivorCount.twin_survivor_count_holds
    RNS.ShareBounds.twin_share_le_two_inv_log_sq_holds

/-- `BrunTwinBound`, `BrunTruncation`, `MertensSecond` → `BrunAnalytic`: Brun's bound on the twin
primes, with every arrow inside the network joined. The one remaining hypothesis is the outside claim
`MertensSecond.mertens_second_remainder` (from PNT+). -/
theorem RNS.BrunAnalytic.twin_prime_count_bound_of_mertens_second
    (h : RNS.MertensSecond.mertens_second_remainder) : RNS.BrunAnalytic.twin_prime_count_bound :=
  RNS.BrunAnalytic.twin_prime_count_bound_step RNS.BrunTwinBound.twin_sifted_bound_holds
    RNS.BrunTwinBound.twin_count_le_sifted_holds RNS.BrunTruncation.esymm_power_bound_holds
    RNS.BrunAnalytic.twin_product_bound_holds (RNS.MertensSecond.prime_reciprocal_upper_step h)

#print axioms RNS.BrunAnalytic.twin_product_bound_holds
#print axioms RNS.BrunAnalytic.twin_prime_count_bound_of_mertens_second

/-- `PatternReciprocals`, `BrunAnalytic` → `BrunTheorem`: Brun's theorem, with every arrow inside the network joined. The
one remaining hypothesis is the outside claim `MertensSecond.mertens_second_remainder` (from PNT+). -/
theorem RNS.BrunTheorem.brun_theorem_of_mertens_second
    (h : RNS.MertensSecond.mertens_second_remainder) : RNS.BrunTheorem.brun_theorem :=
  RNS.BrunTheorem.brun_theorem_step RNS.PatternReciprocals.summable_of_count_bound_rpow_holds
    (RNS.BrunAnalytic.twin_prime_count_bound_of_mertens_second h)

#print axioms RNS.BrunTheorem.brun_theorem_of_mertens_second

/-- `SurvivorCount` → `RandomRotation`: the survival chance under random rotations. -/
theorem RNS.RandomRotation.survivor_share_eq_prod_holds :
    RNS.RandomRotation.survivor_share_eq_prod :=
  RNS.RandomRotation.survivor_share_eq_prod_step RNS.SurvivorCount.general_survivor_count_holds

#print axioms RNS.RandomRotation.survivor_share_eq_prod_holds

/-- `ShareAsymptotics` → `PolyaCutoff`: at Pólya's cutoff the share gives the Hardy–Littlewood
constant with no correction. The remaining hypothesis is the outside claim
`MertensThird.mertens_third_remainder` (from PNT+), through `ShareAsymptotics`. -/
theorem RNS.PolyaCutoff.polya_cutoff_share_of_mertens_third
    (h : RNS.MertensThird.mertens_third_remainder) : RNS.PolyaCutoff.polya_cutoff_share :=
  RNS.PolyaCutoff.polya_cutoff_share_step
    (RNS.ShareAsymptotics.pattern_share_asymptotic_step RNS.SingularSeries.local_density_factorization_holds
      RNS.SingularSeries.factor_multipliable_holds (RNS.MertensThird.mertens_third_limit_step h))

#print axioms RNS.PolyaCutoff.polya_cutoff_share_of_mertens_third

/-- `SingularSeries` → `GapConstant`: the constant for any even gap. -/
theorem RNS.GapConstant.gap_constant_eq_twin_mul_holds : RNS.GapConstant.gap_constant_eq_twin_mul :=
  RNS.GapConstant.gap_constant_eq_twin_mul_step RNS.SingularSeries.factor_multipliable_holds

/-- `SingularSeries`, `TwinConstant` → `GapConstant`: the same with the classical twin constant. -/
theorem RNS.GapConstant.gap_constant_classical_holds : RNS.GapConstant.gap_constant_classical :=
  RNS.GapConstant.gap_constant_classical_step RNS.SingularSeries.factor_multipliable_holds
    RNS.TwinConstant.twin_prime_constant_eq_classical_holds

/-- `SingularSeries` → `GapConstant`: the gap of six has twice the twin constant. -/
theorem RNS.GapConstant.sexy_constant_eq_two_twin_holds : RNS.GapConstant.sexy_constant_eq_two_twin :=
  RNS.GapConstant.sexy_constant_eq_two_twin_step RNS.SingularSeries.factor_multipliable_holds

/-- `SingularSeries` → `GapConstant`: the Goldbach constant. -/
theorem RNS.GapConstant.goldbach_constant_holds : RNS.GapConstant.goldbach_constant :=
  RNS.GapConstant.goldbach_constant_step RNS.SingularSeries.factor_multipliable_holds

#print axioms RNS.GapConstant.gap_constant_eq_twin_mul_holds
#print axioms RNS.GapConstant.gap_constant_classical_holds
#print axioms RNS.GapConstant.sexy_constant_eq_two_twin_holds
#print axioms RNS.GapConstant.goldbach_constant_holds

/-- `BrunPureSieve` → `SmallWheelSurvivors`: Legendre's error is at most 2 to the number of wheels. -/
theorem RNS.SmallWheelSurvivors.legendre_error_holds : RNS.SmallWheelSurvivors.legendre_error :=
  RNS.SmallWheelSurvivors.legendre_error_step RNS.Sawtooth.legendre_count_holds

/-- `BrunPureSieve`, `MertensThird` → `SmallWheelSurvivors`: survivors of the wheels up to log x.
The remaining hypothesis is the outside claim `MertensThird.mertens_third_remainder` (from PNT+). -/
theorem RNS.SmallWheelSurvivors.small_wheel_survivors_of_mertens_third
    (h : RNS.MertensThird.mertens_third_remainder) : RNS.SmallWheelSurvivors.small_wheel_survivors :=
  RNS.SmallWheelSurvivors.small_wheel_survivors_step RNS.SmallWheelSurvivors.legendre_error_holds
    (RNS.MertensThird.mertens_third_limit_step h)

#print axioms RNS.SmallWheelSurvivors.legendre_error_holds
#print axioms RNS.SmallWheelSurvivors.small_wheel_survivors_of_mertens_third

/-- `BrunTitchmarshPNT` → `RailBrunTitchmarsh`: the first bound for the primes of one column in
a short window. The remaining hypothesis is the outside claim
`BrunTitchmarshPNT.primes_between_le` (from PNT+). -/
theorem RNS.RailBrunTitchmarsh.column_window_weak_of_pnt_plus
    (h : RNS.BrunTitchmarshPNT.primes_between_le) : RNS.RailBrunTitchmarsh.column_window_weak :=
  RNS.RailBrunTitchmarsh.column_window_weak_step h

#print axioms RNS.RailBrunTitchmarsh.column_window_weak_of_pnt_plus

/-- `BrunTruncation` → `BrunHooley`: the Brun–Hooley bound (Ford, Theorem 2.3). -/
theorem RNS.BrunHooley.brun_hooley_bound_holds : RNS.BrunHooley.brun_hooley_bound :=
  RNS.BrunHooley.brun_hooley_bound_step RNS.BrunTruncation.truncation_error_holds
    RNS.BrunTruncation.esymm_power_bound_holds

#print axioms RNS.BrunHooley.brun_hooley_bound_holds

/-- `BrunHooley.brun_hooley_bound` → `brun_hooley_bound_primes`: Ford's form, prime wheels in
disjoint ranges with one modulus per choice. -/
theorem RNS.BrunHooley.brun_hooley_bound_primes_holds : RNS.BrunHooley.brun_hooley_bound_primes :=
  RNS.BrunHooley.brun_hooley_bound_primes_step RNS.BrunHooley.brun_hooley_bound_holds

#print axioms RNS.BrunHooley.brun_hooley_bound_primes_holds

/-- `BrunHooley.brun_hooley_bound` → `brun_hooley_bound_exp`: the Brun–Hooley bound, exponential form. -/
theorem RNS.BrunHooley.brun_hooley_bound_exp_holds : RNS.BrunHooley.brun_hooley_bound_exp :=
  RNS.BrunHooley.brun_hooley_bound_exp_step RNS.BrunHooley.brun_hooley_bound_holds

#print axioms RNS.BrunHooley.brun_hooley_bound_exp_holds

/-- `BrunHooley.brun_hooley_bound_exp` → `brun_hooley_order`: bounded ranges give a bounded factor. -/
theorem RNS.BrunHooley.brun_hooley_order_holds : RNS.BrunHooley.brun_hooley_order :=
  RNS.BrunHooley.brun_hooley_order_step RNS.BrunHooley.brun_hooley_bound_exp_holds

#print axioms RNS.BrunHooley.brun_hooley_order_holds

/-- `SelbergBound`, `BrunTwinCount` → `SelbergTwinRails`: Selberg's bound for the twin columns. -/
theorem RNS.SelbergTwinRails.selberg_twin_columns_bound_holds :
    RNS.SelbergTwinRails.selberg_twin_columns_bound :=
  RNS.SelbergTwinRails.selberg_twin_columns_bound_step RNS.SelbergBound.selberg_bound_holds
    RNS.BrunTwinCount.shift_multiples_count_holds

/-- `SelbergTwinRails` → `SelbergTwinRails`: Selberg's bound for twin primes. -/
theorem RNS.SelbergTwinRails.selberg_twin_bound_holds : RNS.SelbergTwinRails.selberg_twin_bound :=
  RNS.SelbergTwinRails.selberg_twin_bound_step RNS.SelbergTwinRails.selberg_twin_columns_bound_holds
    RNS.SelbergTwinRails.twin_selberg_sum_lower_holds

/-- `SelbergBound`, `BrunTwinCount` → `SelbergTwinRails`: Selberg's bound at any gap. -/
theorem RNS.SelbergTwinRails.selberg_gap_bound_holds : RNS.SelbergTwinRails.selberg_gap_bound :=
  RNS.SelbergTwinRails.selberg_gap_bound_step RNS.SelbergBound.selberg_bound_holds
    RNS.BrunTwinCount.shift_multiples_count_holds RNS.SelbergTwinRails.twin_selberg_sum_lower_holds

/-- `SelbergBound`, `BrunTwinCount` → `SelbergTwinRails`: Selberg's bound for Goldbach pairs. -/
theorem RNS.SelbergTwinRails.selberg_goldbach_bound_holds :
    RNS.SelbergTwinRails.selberg_goldbach_bound :=
  RNS.SelbergTwinRails.selberg_goldbach_bound_step RNS.SelbergBound.selberg_bound_holds
    RNS.BrunTwinCount.shift_multiples_count_holds RNS.SelbergTwinRails.twin_selberg_sum_lower_holds

#print axioms RNS.SelbergTwinRails.selberg_twin_columns_bound_holds
#print axioms RNS.SelbergTwinRails.selberg_twin_bound_holds
#print axioms RNS.SelbergTwinRails.selberg_gap_bound_holds
#print axioms RNS.SelbergTwinRails.selberg_goldbach_bound_holds

/-- `SelbergTwinRails` → `GapPairs`: prime pairs at any gap, by the gap's own constant. -/
theorem RNS.GapPairs.gap_pair_bound_holds : RNS.GapPairs.gap_pair_bound :=
  RNS.GapPairs.gap_pair_bound_step RNS.SelbergTwinRails.selberg_gap_bound_holds
    RNS.GapPairs.pair_factor_le_correction_holds

/-- `SelbergTwinRails` → `GapPairs`: Goldbach pairs, by the number's own constant. -/
theorem RNS.GapPairs.goldbach_pair_bound_holds : RNS.GapPairs.goldbach_pair_bound :=
  RNS.GapPairs.goldbach_pair_bound_step RNS.SelbergTwinRails.selberg_goldbach_bound_holds
    RNS.GapPairs.pair_factor_le_correction_holds

/-- `SelbergTwinRails` → `GapPairs`: prime pairs at any gap, by the totient alone. -/
theorem RNS.GapPairs.gap_pair_bound_totient_holds : RNS.GapPairs.gap_pair_bound_totient :=
  RNS.GapPairs.gap_pair_bound_totient_step RNS.SelbergTwinRails.selberg_gap_bound_holds
    RNS.GapPairs.pair_factor_le_correction_holds RNS.GapPairs.correction_le_totient_ratio_sq_holds

/-- `SelbergTwinRails` → `GapPairs`: Goldbach pairs, by the totient alone. -/
theorem RNS.GapPairs.goldbach_pair_bound_totient_holds : RNS.GapPairs.goldbach_pair_bound_totient :=
  RNS.GapPairs.goldbach_pair_bound_totient_step RNS.SelbergTwinRails.selberg_goldbach_bound_holds
    RNS.GapPairs.pair_factor_le_correction_holds RNS.GapPairs.correction_le_totient_ratio_sq_holds

#print axioms RNS.GapPairs.gap_pair_bound_holds
#print axioms RNS.GapPairs.goldbach_pair_bound_holds
#print axioms RNS.GapPairs.gap_pair_bound_totient_holds
#print axioms RNS.GapPairs.goldbach_pair_bound_totient_holds

/-- `BrocardPrediction`: the twin prediction's closed form, from the closed form of the cycling-only count. -/
theorem RNS.BrocardPrediction.twin_prediction_closed_form_holds :
    RNS.BrocardPrediction.twin_prediction_closed_form :=
  RNS.BrocardPrediction.twin_prediction_closed_form_step
    RNS.BrocardPrediction.cycling_blocked_closed_form_holds

#print axioms RNS.BrocardPrediction.twin_prediction_closed_form_holds

/-- `SelbergTwinRails` → `Schnirelmann`: the second moment of the Goldbach pairs. -/
theorem RNS.Schnirelmann.goldbach_second_moment_holds : RNS.Schnirelmann.goldbach_second_moment :=
  RNS.Schnirelmann.goldbach_second_moment_step RNS.SelbergTwinRails.selberg_goldbach_bound_holds
    RNS.Schnirelmann.pair_factor_second_moment_holds

/-- `Schnirelmann`: a positive share of numbers are sums of two primes. -/
theorem RNS.Schnirelmann.prime_pair_sums_density_holds : RNS.Schnirelmann.prime_pair_sums_density :=
  RNS.Schnirelmann.prime_pair_sums_density_step RNS.Schnirelmann.goldbach_first_moment_holds
    RNS.Schnirelmann.goldbach_second_moment_holds

/-- `Schnirelmann`: the basis theorem from Schnirelmann's inequality. -/
theorem RNS.Schnirelmann.schnirelmann_basis_holds : RNS.Schnirelmann.schnirelmann_basis :=
  RNS.Schnirelmann.schnirelmann_basis_step RNS.Schnirelmann.schnirelmann_inequality_holds

/-- `Schnirelmann`: every number from 2 on is a sum of boundedly many primes. -/
theorem RNS.Schnirelmann.schnirelmann_bounded_sum_holds : RNS.Schnirelmann.schnirelmann_bounded_sum :=
  RNS.Schnirelmann.schnirelmann_bounded_sum_step RNS.Schnirelmann.prime_pair_sums_density_holds
    RNS.Schnirelmann.schnirelmann_basis_holds

#print axioms RNS.Schnirelmann.goldbach_second_moment_holds
#print axioms RNS.Schnirelmann.prime_pair_sums_density_holds
#print axioms RNS.Schnirelmann.schnirelmann_basis_holds
#print axioms RNS.Schnirelmann.schnirelmann_bounded_sum_holds

/-- `GapPairs` → `PatternReciprocals`: every pattern of two or more, at most a constant times N / log² N. -/
theorem RNS.PatternReciprocals.pattern_count_bound_holds :
    RNS.PatternReciprocals.pattern_count_bound :=
  RNS.PatternReciprocals.pattern_count_bound_step RNS.GapPairs.gap_pair_bound_totient_holds

/-- `PatternReciprocals`: reciprocal sums converge for every pattern of two or more. -/
theorem RNS.PatternReciprocals.pattern_reciprocal_summable_holds :
    RNS.PatternReciprocals.pattern_reciprocal_summable :=
  RNS.PatternReciprocals.pattern_reciprocal_summable_step
    RNS.PatternReciprocals.summable_of_count_bound_rpow_holds
    RNS.PatternReciprocals.pattern_count_bound_holds

#print axioms RNS.PatternReciprocals.pattern_count_bound_holds
#print axioms RNS.PatternReciprocals.pattern_reciprocal_summable_holds

/-- `SelbergBound`, `BadWheels` → `PatternUpperBound`: Selberg's bound for any pattern of linear forms. -/
theorem RNS.PatternUpperBound.pattern_sieve_bound_holds :
    RNS.PatternUpperBound.pattern_sieve_bound :=
  RNS.PatternUpperBound.pattern_sieve_bound_step RNS.SelbergBound.selberg_bound_holds
    RNS.PatternUpperBound.pattern_multiples_count_holds RNS.BadWheels.blocked_le_card_holds

/-- `BadWheels` → `PatternUpperBound`: the pattern sum grows like log^k of the level. -/
theorem RNS.PatternUpperBound.pattern_selberg_sum_lower_holds :
    RNS.PatternUpperBound.pattern_selberg_sum_lower :=
  RNS.PatternUpperBound.pattern_selberg_sum_lower_step RNS.BadWheels.blocked_le_card_holds
    RNS.BadWheels.blocked_eq_card_iff_holds

/-- `PatternUpperBound`: every pattern of linear forms is at most its conjectured order. -/
theorem RNS.PatternUpperBound.pattern_count_le_holds :
    RNS.PatternUpperBound.pattern_count_le :=
  RNS.PatternUpperBound.pattern_count_le_step RNS.PatternUpperBound.pattern_sieve_bound_holds
    RNS.PatternUpperBound.pattern_selberg_sum_lower_holds RNS.BadWheels.blocked_le_card_holds

#print axioms RNS.PatternUpperBound.pattern_sieve_bound_holds
#print axioms RNS.PatternUpperBound.pattern_selberg_sum_lower_holds
#print axioms RNS.PatternUpperBound.pattern_count_le_holds

/-- `PatternUpperBound`, `BadWheels` → `GermainReciprocals`: the Sophie Germain count. -/
theorem RNS.GermainReciprocals.germain_count_le_holds :
    RNS.GermainReciprocals.germain_count_le :=
  RNS.GermainReciprocals.germain_count_le_step RNS.PatternUpperBound.pattern_count_le_holds
    RNS.BadWheels.blocked_le_card_holds RNS.BadWheels.blocked_eq_card_iff_holds

/-- `PatternReciprocals` → `GermainReciprocals`: the Sophie Germain reciprocals add up. -/
theorem RNS.GermainReciprocals.germain_reciprocal_summable_holds :
    RNS.GermainReciprocals.germain_reciprocal_summable :=
  RNS.GermainReciprocals.germain_reciprocal_summable_step
    RNS.PatternReciprocals.summable_of_count_bound_rpow_holds
    RNS.GermainReciprocals.germain_count_le_holds

/-- `PatternUpperBound`, `BadWheels` → `GapPairs`: pairs at any gap by the gap's own correction. -/
theorem RNS.GapPairs.gap_pair_bound_ford_holds : RNS.GapPairs.gap_pair_bound_ford :=
  RNS.GapPairs.gap_pair_bound_ford_step RNS.PatternUpperBound.pattern_count_le_holds
    RNS.BadWheels.blocked_le_card_holds RNS.BadWheels.blocked_eq_card_iff_holds

/-- `GapPairs`: pairs at any gap by the gap over its totient, Ford's form. -/
theorem RNS.GapPairs.gap_pair_bound_ford_totient_holds : RNS.GapPairs.gap_pair_bound_ford_totient :=
  RNS.GapPairs.gap_pair_bound_ford_totient_step RNS.GapPairs.gap_pair_bound_ford_holds
    RNS.GapPairs.correction_le_two_totient_ratio_holds

#print axioms RNS.GermainReciprocals.germain_count_le_holds
#print axioms RNS.GermainReciprocals.germain_reciprocal_summable_holds
#print axioms RNS.GapPairs.gap_pair_bound_ford_holds
#print axioms RNS.GapPairs.gap_pair_bound_ford_totient_holds

/-- `UnitSquares24` → `BrocardWindowLength`: the window between two prime squares is a multiple of 24. -/
theorem RNS.BrocardWindowLength.window_length_mod_24_holds :
    RNS.BrocardWindowLength.window_length_mod_24 :=
  RNS.BrocardWindowLength.window_length_mod_24_step RNS.UnitSquares24.prime_sq_mod_24_holds

/-- `HasseCurve`: the supersingular count from the supersingular sum. -/
theorem RNS.HasseCurve.three_consecutive_point_count_holds :
    RNS.HasseCurve.three_consecutive_point_count :=
  RNS.HasseCurve.three_consecutive_point_count_step RNS.HasseCurve.three_consecutive_sum_zero_holds

/-- `StepanovWeil` → `HasseCurve`: Hasse's bound for three consecutive positions. Conditional:
the one remaining hypothesis is the cited claim `StepanovWeil.weil_pattern_bound`. -/
theorem RNS.HasseCurve.hasse_bound_of_weil (h : RNS.StepanovWeil.weil_pattern_bound) :
    RNS.HasseCurve.hasse_bound :=
  RNS.HasseCurve.hasse_bound_step h

/-- `UnitSquares24` → `BirchTateRational`: w₂ of the rationals is 24, and 24 times ζ(−1) is −2. -/
theorem RNS.BirchTateRational.w2_times_zeta_holds : RNS.BirchTateRational.w2_times_zeta :=
  RNS.BirchTateRational.w2_times_zeta_step RNS.UnitSquares24.units_square_one_iff_holds
    RNS.BirchTateRational.zeta_neg_one_holds

#print axioms RNS.BrocardWindowLength.window_length_mod_24_holds
#print axioms RNS.HasseCurve.three_consecutive_point_count_holds
#print axioms RNS.HasseCurve.hasse_bound_of_weil
#print axioms RNS.BirchTateRational.w2_times_zeta_holds

/-- `QuadraticCharSum` → `HasseCurve`: the second moment of Jacobsthal's sums. -/
theorem RNS.HasseCurve.jacobsthal_second_moment_holds : RNS.HasseCurve.jacobsthal_second_moment :=
  RNS.HasseCurve.jacobsthal_second_moment_step RNS.QuadraticCharSum.pair_char_sum_distinct_holds
    RNS.QuadraticCharSum.pair_char_sum_equal_holds

/-- `HasseCurve`: Hasse's bound for three consecutive positions, unconditionally, from
Jacobsthal's sums (no input from Weil). -/
theorem RNS.HasseCurve.hasse_bound_holds : RNS.HasseCurve.hasse_bound :=
  RNS.HasseCurve.hasse_bound_of_moment_step RNS.HasseCurve.jacobsthal_twist_holds
    RNS.HasseCurve.jacobsthal_second_moment_holds

#print axioms RNS.HasseCurve.jacobsthal_second_moment_holds
#print axioms RNS.HasseCurve.hasse_bound_holds

/-- `ModulusLift` → `TeamShift`: the team stays in place because stretching the lap moves nobody. -/
theorem RNS.TeamShift.team_shift_holds : RNS.TeamShift.team_shift :=
  RNS.TeamShift.team_shift_holds_from RNS.ModulusLift.far_scale_holds

/-- Rosenfeld's reduction, with `team_shift` plugged in. -/
theorem RNS.TeamShift.team_shift_step_holds : RNS.TeamShift.team_shift_step :=
  RNS.TeamShift.team_shift_step_holds_from RNS.TeamShift.team_shift_holds

#print axioms RNS.TeamShift.team_shift_holds
#print axioms RNS.TeamShift.team_shift_step_holds

/-- `FieldSizeTimes` → `SmallDivisorPulse`: at time 1/j a speed not divisible by j is far enough. -/
theorem RNS.SmallDivisorPulse.small_divisor_time_works_holds :
    RNS.SmallDivisorPulse.small_divisor_time_works :=
  RNS.SmallDivisorPulse.small_divisor_time_works_step RNS.FieldSizeTimes.field_size_far_iff_holds

/-- The small numbers divide the product of a counterexample's speeds, with the claim above plugged
in. -/
theorem RNS.SmallDivisorPulse.counterexample_lcm_dvd_product_holds :
    RNS.SmallDivisorPulse.counterexample_lcm_dvd_product :=
  RNS.SmallDivisorPulse.counterexample_lcm_dvd_product_step
    RNS.SmallDivisorPulse.small_divisor_time_works_holds

#print axioms RNS.SmallDivisorPulse.small_divisor_time_works_holds
#print axioms RNS.SmallDivisorPulse.counterexample_lcm_dvd_product_holds

/-- `TeamShift`, `ModulusLift` → `ResidueReduction`: a passing residue check forces the wheel into every
counterexample. Conditional only through the hypotheses inside the claim (the conjecture for
one runner fewer, and the residue check itself). -/
theorem RNS.ResidueReduction.residue_check_forces_divisor_holds :
    RNS.ResidueReduction.residue_check_forces_divisor :=
  RNS.ResidueReduction.residue_check_forces_divisor_step RNS.TeamShift.team_shift_holds
    RNS.ModulusLift.good_residues_holds

#print axioms RNS.ResidueReduction.residue_check_forces_divisor_holds

/-- `FieldSizeTimes` → `TightFromBlockedRun`: several runners sped up from blocked runs give a
tight lonely-runner set (Goddyn and Wong, Theorem 3.1). -/
theorem RNS.TightFromBlockedRun.several_acceleration_tight_holds :
    RNS.TightFromBlockedRun.several_acceleration_tight :=
  RNS.TightFromBlockedRun.several_acceleration_tight_step RNS.FieldSizeTimes.field_size_far_iff_holds

#print axioms RNS.TightFromBlockedRun.several_acceleration_tight_holds

/-- `CRT` → `GoldbachStacks`: no combined cycle of wheels forces a gap. -/
theorem RNS.GoldbachStacks.wheels_no_gap_holds : RNS.GoldbachStacks.wheels_no_gap :=
  RNS.GoldbachStacks.wheels_no_gap_step RNS.CRT.crt_map_bijective_holds

#print axioms RNS.GoldbachStacks.wheels_no_gap_holds

/-- `CollatzHub` → `TerrasStoppingTime`: every shape has an ending. -/
theorem RNS.TerrasStoppingTime.shape_realized_holds : RNS.TerrasStoppingTime.shape_realized :=
  RNS.TerrasStoppingTime.shape_realized_step RNS.CollatzHub.ending_decides_holds
    RNS.CollatzHub.fork_rules_holds

/-- `CollatzHub` → `TerrasStoppingTime`: the values of the coefficient stopping time. -/
theorem RNS.TerrasStoppingTime.terras_values_holds : RNS.TerrasStoppingTime.terras_values :=
  RNS.TerrasStoppingTime.terras_values_step RNS.CollatzHub.ending_decides_holds
    RNS.CollatzHub.fork_rules_holds

/-- `CollatzHub` → `TerrasStoppingTime`: fixed on the residue class modulo `2^k`. -/
theorem RNS.TerrasStoppingTime.coeff_stop_coset_holds : RNS.TerrasStoppingTime.coeff_stop_coset :=
  RNS.TerrasStoppingTime.coeff_stop_coset_step RNS.CollatzHub.ending_decides_holds

/-- `CollatzHub` → `TerrasStoppingTime`: the coefficient stopping time comes first. -/
theorem RNS.TerrasStoppingTime.coeff_stop_le_stop_holds :
    RNS.TerrasStoppingTime.coeff_stop_le_stop :=
  RNS.TerrasStoppingTime.coeff_stop_le_stop_step RNS.CollatzHub.syr_landing_holds

/-- `CollatzHub` → `TerrasStoppingTime`: the finite-block law for paradoxical sequences. -/
theorem RNS.TerrasStoppingTime.paradox_block_holds : RNS.TerrasStoppingTime.paradox_block :=
  RNS.TerrasStoppingTime.paradox_block_step RNS.CollatzHub.syr_carry_holds

#print axioms RNS.TerrasStoppingTime.paradox_block_holds
#print axioms RNS.TerrasStoppingTime.shape_realized_holds
#print axioms RNS.TerrasStoppingTime.terras_values_holds
#print axioms RNS.TerrasStoppingTime.coeff_stop_coset_holds
#print axioms RNS.TerrasStoppingTime.coeff_stop_le_stop_holds

/-- `CollatzHub` → `SmallCycles`: no small positive Collatz cycles (conditional on `EllisonWeak`). -/
theorem RNS.SmallCycles.no_small_cycles_holds : RNS.SmallCycles.no_small_cycles :=
  RNS.SmallCycles.no_small_cycles_step RNS.CollatzHub.syr_landing_holds

#print axioms RNS.SmallCycles.no_small_cycles_holds

/-- `CollatzHub` → `CollatzLaws`: the same-quotient law. -/
theorem RNS.CollatzLaws.same_quotient_holds : RNS.CollatzLaws.same_quotient :=
  RNS.CollatzLaws.same_quotient_step RNS.CollatzHub.syr_carry_holds
    RNS.CollatzHub.ending_decides_holds

/-- `CollatzHub` → `CollatzLaws`: what follows a run is periodic in the run length. -/
theorem RNS.CollatzLaws.run_periodic_holds : RNS.CollatzLaws.run_periodic :=
  RNS.CollatzLaws.run_periodic_step RNS.CollatzHub.syr_carry_holds

#print axioms RNS.CollatzLaws.same_quotient_holds
#print axioms RNS.CollatzLaws.run_periodic_holds

/-- `UnitSquares24` → `BrocardPhases`: the slot classes on the 6n±1 tracks. -/
theorem RNS.BrocardPhases.slot_classes_holds : RNS.BrocardPhases.slot_classes :=
  RNS.BrocardPhases.slot_classes_step RNS.UnitSquares24.prime_sq_mod_24_holds

/-- `UnitSquares24` → `BrocardPhases`: slots on the cycle of 24. -/
theorem RNS.BrocardPhases.slot_mod_24_holds : RNS.BrocardPhases.slot_mod_24 :=
  RNS.BrocardPhases.slot_mod_24_step RNS.UnitSquares24.prime_sq_mod_24_holds

/-- `Sawtooth` → `BrocardPhases`: the Step C identity (primes = main term − phase error). -/
theorem RNS.BrocardPhases.step_c_identity_holds : RNS.BrocardPhases.step_c_identity :=
  RNS.BrocardPhases.step_c_identity_step RNS.Sawtooth.legendre_count_holds

/-- `Sawtooth` → `BrocardPhases`: Brocard at one base prime as one inequality. -/
theorem RNS.BrocardPhases.brocard_at_iff_holds : RNS.BrocardPhases.brocard_at_iff :=
  RNS.BrocardPhases.brocard_at_iff_step RNS.Sawtooth.legendre_count_holds

#print axioms RNS.BrocardPhases.slot_classes_holds
#print axioms RNS.BrocardPhases.slot_mod_24_holds
#print axioms RNS.BrocardPhases.step_c_identity_holds
#print axioms RNS.BrocardPhases.brocard_at_iff_holds

/-- `PrimeGapCMS` and `AlpogeRH` → `BrocardPhases`: windows with a large gap hold four primes.
Both inputs stay named hypotheses: the bound is cited and the Riemann hypothesis's
proof (Alpöge, 2026) is not rebuilt here. -/
theorem RNS.BrocardPhases.large_gap_windows_of (hcms : RNS.PrimeGapCMS.cms_prime_gap)
    (hrh : RNS.AlpogeRH.riemann_hypothesis) : RNS.BrocardPhases.large_gap_windows :=
  RNS.BrocardPhases.large_gap_windows_step hcms hrh

#print axioms RNS.BrocardPhases.large_gap_windows_of

/-- `UnitSquares24` → `BrocardPhases`: the slots on each track of the window. -/
theorem RNS.BrocardPhases.column_slot_count_holds : RNS.BrocardPhases.column_slot_count :=
  RNS.BrocardPhases.column_slot_count_step RNS.UnitSquares24.prime_sq_mod_24_holds

/-- `Sawtooth` → `BrocardPhases`: the Step C identity one track at a time. -/
theorem RNS.BrocardPhases.column_step_c_holds : RNS.BrocardPhases.column_step_c :=
  RNS.BrocardPhases.column_step_c_step RNS.Sawtooth.column_legendre_count_holds

/-- `Sawtooth` → `BrocardPhases`: Brocard at one base prime, by tracks. -/
theorem RNS.BrocardPhases.brocard_at_iff_columns_holds : RNS.BrocardPhases.brocard_at_iff_columns :=
  RNS.BrocardPhases.brocard_at_iff_columns_step RNS.Sawtooth.column_legendre_count_holds

#print axioms RNS.BrocardPhases.column_slot_count_holds
#print axioms RNS.BrocardPhases.column_step_c_holds
#print axioms RNS.BrocardPhases.brocard_at_iff_columns_holds

/-- `Wheel6` → `GoldbachStacks`: the rail rule. -/
theorem RNS.GoldbachStacks.rail_rule_holds : RNS.GoldbachStacks.rail_rule :=
  RNS.GoldbachStacks.rail_rule_step RNS.Wheel6.prime_gt_three_is_candidate_holds

/-- `Wheel6` → `GoldbachStacks`: the distance rule. -/
theorem RNS.GoldbachStacks.distance_rule_holds : RNS.GoldbachStacks.distance_rule :=
  RNS.GoldbachStacks.distance_rule_step RNS.Wheel6.prime_gt_three_is_candidate_holds

#print axioms RNS.GoldbachStacks.rail_rule_holds
#print axioms RNS.GoldbachStacks.distance_rule_holds

/-- `UniformSubdivision`, `BuchstabIdentity` → `DiscrepancyBound`: adding one wheel at most doubles
the discrepancy bound, minus one over the new prime. -/
theorem RNS.DiscrepancyBound.discrepancy_bound_insert_holds :
    RNS.DiscrepancyBound.discrepancy_bound_insert :=
  RNS.DiscrepancyBound.discrepancy_bound_insert_step RNS.UniformSubdivision.frozen_wheels_repeat_holds
    RNS.BuchstabIdentity.legendre_phi_recurrence_holds

#print axioms RNS.DiscrepancyBound.discrepancy_bound_insert_holds

/-- `SquareRootShield` → `TwinSquareWindow`. -/
theorem RNS.TwinSquareWindow.open_below_next_square_holds : RNS.TwinSquareWindow.open_below_next_square :=
  RNS.TwinSquareWindow.open_below_next_square_step RNS.SquareRootShield.square_root_shield_holds

/-- `SquareRootShield` → `TwinSquareWindow`. -/
theorem RNS.TwinSquareWindow.twin_window_iff_holds : RNS.TwinSquareWindow.twin_window_iff :=
  RNS.TwinSquareWindow.twin_window_iff_step RNS.SquareRootShield.square_root_shield_holds

#print axioms RNS.TwinSquareWindow.open_below_next_square_holds
#print axioms RNS.TwinSquareWindow.twin_window_iff_holds

/-- `BrunTwinBound`, `BrunTruncation`, `BrunAnalytic`, `MertensSecond` → `BrunSharp`: Brun's twin
bound with log log squared, with every arrow inside the network joined. The one remaining hypothesis
is the outside claim `MertensSecond.mertens_second_remainder` (from PNT+). -/
theorem RNS.BrunSharp.twin_count_loglog_of_mertens_second
    (h : RNS.MertensSecond.mertens_second_remainder) : RNS.BrunSharp.twin_count_loglog :=
  RNS.BrunSharp.twin_count_loglog_step RNS.BrunTwinBound.twin_sifted_bound_holds
    RNS.BrunTwinBound.twin_count_le_sifted_holds RNS.BrunTruncation.esymm_power_bound_holds
    RNS.BrunAnalytic.twin_product_bound_holds (RNS.MertensSecond.prime_reciprocal_upper_step h)

#print axioms RNS.BrunSharp.twin_count_loglog_of_mertens_second

/-- `PrimeNumberTheorem`, `SelbergTwinRails`, `Schnirelmann` → `ErdosSmallGaps`: gaps below the
average infinitely often, with every arrow inside the network joined. The one remaining hypothesis is
the outside claim `PrimeNumberTheorem.pnt_equivalent` (from PNT+). -/
theorem RNS.ErdosSmallGaps.erdos_small_gaps_of_pnt (h : RNS.PrimeNumberTheorem.pnt_equivalent) :
    RNS.ErdosSmallGaps.erdos_small_gaps :=
  RNS.ErdosSmallGaps.erdos_small_gaps_step (RNS.PrimeNumberTheorem.prime_number_theorem_step h)
    RNS.SelbergTwinRails.selberg_gap_bound_holds RNS.Schnirelmann.pair_factor_second_moment_holds

#print axioms RNS.ErdosSmallGaps.erdos_small_gaps_of_pnt

/-- `SmoothNumbers`, `MertensFirstTauCeti` → `BandSmoothCount`: the count of numbers built from a band
of wheels. The one remaining hypothesis is the outside claim
`MertensFirstTauCeti.mertens_first_upper` (from Tau Ceti). -/
theorem RNS.BandSmoothCount.band_smooth_bound_of_mertens_first
    (h : RNS.MertensFirstTauCeti.mertens_first_upper) : RNS.BandSmoothCount.band_smooth_bound :=
  RNS.BandSmoothCount.band_smooth_bound_step RNS.SmoothNumbers.rankin_upper_holds h

#print axioms RNS.BandSmoothCount.band_smooth_bound_of_mertens_first

/-- `ErdosRankin`, `BandSmoothCount`, `PrimeNumberTheorem`, `MertensTauCeti`, `MertensSecond` →
`ErdosRankinBound`: Rankin's bound for the longest blocked run, with every arrow inside the network
joined. The remaining hypotheses are outside claims: `PrimeNumberTheorem.pnt_equivalent` and
`MertensSecond.mertens_second_remainder` (from PNT+), `MertensTauCeti.mertens_third_limit` and
`MertensFirstTauCeti.mertens_first_upper` (from Tau Ceti). -/
theorem RNS.ErdosRankinBound.erdos_rankin_bound_of_outside
    (hpnt : RNS.PrimeNumberTheorem.pnt_equivalent) (hmt : RNS.MertensTauCeti.mertens_third_limit)
    (hms : RNS.MertensSecond.mertens_second_remainder)
    (hmf : RNS.MertensFirstTauCeti.mertens_first_upper) :
    RNS.ErdosRankinBound.erdos_rankin_bound :=
  RNS.ErdosRankinBound.erdos_rankin_bound_step RNS.ErdosRankin.erdos_rankin_cover_holds
    (RNS.BandSmoothCount.band_smooth_bound_of_mertens_first hmf)
    (RNS.PrimeNumberTheorem.prime_number_theorem_step hpnt) hmt
    (RNS.MertensSecond.prime_reciprocal_upper_step hms)

#print axioms RNS.ErdosRankinBound.erdos_rankin_bound_of_outside

/-- `ModulusLift` → `ThreeKindTimes`: dividing out a common factor, the lonely moment carried back
by stretching the lap. -/
theorem RNS.ThreeKindTimes.common_factor_reduction_holds : RNS.ThreeKindTimes.common_factor_reduction :=
  RNS.ThreeKindTimes.common_factor_reduction_step RNS.ModulusLift.far_scale_holds

/-- `ModulusLift` → `ThreeKindTimes`: the three kinds give the conjecture. -/
theorem RNS.ThreeKindTimes.three_kinds_cover_step_holds : RNS.ThreeKindTimes.three_kinds_cover_step :=
  RNS.ThreeKindTimes.three_kinds_cover_step_holds_from RNS.ModulusLift.far_scale_holds

/-- `ModulusLift` → `ThreeKindTimes`: the prime pattern gives prime fields. -/
theorem RNS.ThreeKindTimes.prime_times_step_holds : RNS.ThreeKindTimes.prime_times_step :=
  RNS.ThreeKindTimes.prime_times_step_holds_from RNS.ModulusLift.far_scale_holds

#print axioms RNS.ThreeKindTimes.common_factor_reduction_holds
#print axioms RNS.ThreeKindTimes.three_kinds_cover_step_holds
#print axioms RNS.ThreeKindTimes.prime_times_step_holds

/-- `PigeonholeWheel` → `TwinLift`: one closed copy for each number of the twin pair, so two. -/
theorem RNS.TwinLift.twin_lift_two_blocked_holds : RNS.TwinLift.twin_lift_two_blocked :=
  RNS.TwinLift.twin_lift_two_blocked_step RNS.PigeonholeWheel.one_closed_copy_holds

#print axioms RNS.TwinLift.twin_lift_two_blocked_holds

/-- `TwinLift` → `TwinLift`: two blocked copies, so `q - 2` open ones. -/
theorem RNS.TwinLift.twin_lift_count_holds : RNS.TwinLift.twin_lift_count :=
  RNS.TwinLift.twin_lift_count_step RNS.TwinLift.twin_lift_two_blocked_holds

#print axioms RNS.TwinLift.twin_lift_count_holds

/-- `AlmostPrimeWindow` → `ChenWeights`: below the cube, no small factor means at most two prime
factors. -/
theorem RNS.ChenWeights.chen_weight_le_holds : RNS.ChenWeights.chen_weight_le :=
  RNS.ChenWeights.chen_weight_le_step RNS.AlmostPrimeWindow.window_almost_prime_holds

#print axioms RNS.ChenWeights.chen_weight_le_holds

/-- `TwinSquareWindow` → `GapConjectures`: below the next prime's square, an unblocked number is
prime, so four unblocked numbers above p² give four primes before q². -/
theorem RNS.GapConjectures.brocard_of_four_survivors_holds :
    RNS.GapConjectures.brocard_of_four_survivors :=
  RNS.GapConjectures.brocard_of_four_survivors_step
    RNS.TwinSquareWindow.open_below_next_square_holds

#print axioms RNS.GapConjectures.brocard_of_four_survivors_holds
