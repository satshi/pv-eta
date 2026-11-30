import PVEta
import Lean.Util.CollectAxioms

/-!
Audit every kernel-safe declaration in the PVEta namespace, then print the dependencies of
selected principal results. This checks global axioms, not theorem hypotheses.
The audit is a build-time metaprogram, not an oracle used to prove any theorem.
-/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  -- Lean 4.19 also stores unsafe compiler IR helpers in the environment.
  -- They are not logical declarations and cannot be used in safe proofs.
  let names := env.constants.toList.filterMap fun (name, info) =>
    if (`PVEta).isPrefixOf name && !info.isUnsafe then some name else none
  if names.isEmpty then
    throwError "The audit did not find any PVEta declarations"
  -- One traversal with a shared visited set: every axiom reachable from some PVEta
  -- declaration is collected, so this is the union of the per-declaration axiom sets.
  let ((), st) := ((names.forM fun n => CollectAxioms.collect n).run env).run {}
  for ax in st.axioms do
    unless allowed.contains ax do
      throwError "A PVEta declaration depends on the disallowed axiom {ax}"
  logInfo m!"Axiom audit passed for {names.length} kernel-safe PVEta declarations."

#print axioms PVEta.coefficient_sum
#print axioms PVEta.orderFour_moments
#print axioms PVEta.scalar_arctan_identity
#print axioms PVEta.Regulator.kernel_bound
#print axioms PVEta.Regulator.tendsto_kernel
#print axioms PVEta.Regulator.hasSum_angle
#print axioms PVEta.Regulator.summable_abs_angle
#print axioms PVEta.Regulator.tendsto_phaseLift
#print axioms PVEta.normalize_groupedFactor
#print axioms PVEta.Regulator.hasProd_normalized
#print axioms PVEta.Regulator.tendsto_normalized_product
#print axioms PVEta.Regulator.tendsto_halfPhase
#print axioms PVEta.unitPhase_half_sq
-- Checks of explicit formulas in the manuscript (PaperChecks.lean, Symmetric.lean)
#print axioms PVEta.orderFour_groupedFactor
#print axioms PVEta.binomialRegulator_bound
#print axioms PVEta.gamma_neg_half
#print axioms PVEta.gamma_neg_three_halves
#print axioms PVEta.choose_even_of_even_of_odd
#print axioms PVEta.zeroMode_factor
#print axioms PVEta.zeroMode_product_pos
#print axioms PVEta.heatTrace_eq_zero_of_symmetric
#print axioms PVEta.etaHeat_eq_zero_of_symmetric
#print axioms PVEta.Regulator.phaseLift_eq_zero_of_symmetric
-- Satisfiability of the hypotheses (NonVacuity.lean)
#print axioms PVEta.spectralHypotheses_of_summable_inv
#print axioms PVEta.pairedSpectrum_hypotheses
#print axioms PVEta.shiftedSpectrum_hypotheses
#print axioms PVEta.etaHeat_shiftedSpectrum
#print axioms PVEta.orderFour_pairedSpectrum_phase
#print axioms PVEta.orderFour_shiftedSpectrum_phase
-- Weyl and Bismut–Freed type input (WeylBF.lean, BinomialMoments.lean)
#print axioms PVEta.Regulator.abs_kernel_le_pow
#print axioms PVEta.Regulator.spectralHypotheses_of_weyl_bf
#print axioms PVEta.Regulator.tendsto_normalized_product_of_weyl_bf
#print axioms PVEta.orderFour_tendsto_of_weyl_bf
#print axioms PVEta.altMoment_eq_zero
#print axioms PVEta.binomialRegulator_odd_moment
#print axioms PVEta.binomialRegulator_tendsto_of_weyl_bf
-- The spectral eta function, Lemma 2.2 (EtaFunction.lean)
#print axioms PVEta.etaSeries_term_ofReal
#print axioms PVEta.etaMellin_eq_etaSeries
#print axioms PVEta.etaMellin_differentiableOn
#print axioms PVEta.etaMellin_zero
#print axioms PVEta.etaSeries_continuation
#print axioms PVEta.eq_etaHeat_of_continuation
#print axioms PVEta.binomialRegulator_tendsto_spectralEta
-- Negative physical mass and zero modes, Theorem 5.1 (NegativeMass.lean)
#print axioms PVEta.negMass_angle
#print axioms PVEta.normalize_negMassFactor
#print axioms PVEta.normalize_negMassFactor_zero
#print axioms PVEta.shifted_moment
#print axioms PVEta.negMassRegulator_odd_moment
#print axioms PVEta.negMassRegulator_spectralHypotheses_of_weyl_bf
#print axioms PVEta.negMass_tendsto_nonzero
#print axioms PVEta.negMass_tendsto
#print axioms PVEta.negMass_tendsto_halfPhase
#print axioms PVEta.negMass_tendsto_spectralEta
-- The modulus, Theorem 3.1 (Modulus.lean)
#print axioms PVEta.frullani
#print axioms PVEta.Regulator.logModulus_eq_integral
#print axioms PVEta.Regulator.hasSum_logModulus
#print axioms PVEta.Regulator.abs_heatB_le_pow
#print axioms PVEta.Regulator.modulus_integrable_of_weyl
#print axioms PVEta.integral_rpow_mul_one_add_sum_exp
#print axioms PVEta.Regulator.integral_heatB_rpow
#print axioms PVEta.Regulator.hasSum_logModulus_of_weyl
#print axioms PVEta.Regulator.tendsto_logModulus
#print axioms PVEta.Regulator.groupedFactor_eq_exp
#print axioms PVEta.Regulator.hasProd_groupedFactor
#print axioms PVEta.Regulator.tendsto_product
#print axioms PVEta.Regulator.tendsto_norm_product
#print axioms PVEta.binomialRegulator_moment
#print axioms PVEta.binomialRegulator_tendsto_product
-- Pfaffians, Theorem 4.1 (Pfaffian.lean)
#print axioms PVEta.pfaffian_congr_smul
#print axioms PVEta.Quaternionic.omega_swap
#print axioms PVEta.Quaternionic.formA_swap
#print axioms PVEta.Quaternionic.pfaffian_formA
#print axioms PVEta.Quaternionic.pfaffian_ratio
#print axioms PVEta.Quaternionic.pfaffian_omega_quatList
#print axioms PVEta.Quaternionic.pfaffian_ratio_quatList
#print axioms PVEta.etaHeat_pair
#print axioms PVEta.binomialRegulator_pfaffian
-- Massless determinants with the kernel omitted, Proposition 5.2 (Primed.lean)
#print axioms PVEta.Regulator.integral_heatB_div
#print axioms PVEta.Regulator.tendsto_integral_heatB_div
#print axioms PVEta.Regulator.hasSum_logModulus_primed
#print axioms PVEta.Regulator.tendsto_logModulus_primed
#print axioms PVEta.binomialRegulator_tendsto_primed
#print axioms PVEta.binomialRegulator_pfaffian_primed
-- The zeta-regularized determinant, Proposition 3.4 (Zeta.lean)
#print axioms PVEta.differentiableOn_zetaCont
#print axioms PVEta.mellin_heatK
#print axioms PVEta.zetaCont_eq_zetaSeries
#print axioms PVEta.zetaParts_eq_mellin_heatQ
#print axioms PVEta.gamma_mul_zetaCont
#print axioms PVEta.integrable_heatQ_div
#print axioms PVEta.hasDerivAt_zetaCont_zero
#print axioms PVEta.deriv_zeta_zero
#print axioms PVEta.exists_zeta_continuation
#print axioms PVEta.modulus_eq_sqrt_det_zeta
#print axioms PVEta.binomialRegulator_tendsto_det_zeta
