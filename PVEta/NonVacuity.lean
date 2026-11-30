import PVEta.Symmetric

/-!
# The spectral hypotheses are satisfiable

`SpectralHypotheses` is not vacuous. If `∑ 1/|λ_k| < ∞`, its first three fields
hold for every regulator: the kernel is bounded by `∑ |c_j| b_j M`, and
`∫_0^∞ |λ| e^{-tλ²} dt = 1/|λ|`.

Two explicit spectra are treated.
* `pairedSpectrum` = `{±2^(m+1)}`: symmetric, `η_heat = 0`, phase limit `1`.
* `shiftedSpectrum` = `{1} ∪ {±2^(m+1)}`: `η_heat = 1`, phase limit `exp(-iπ/2)`.

These are toy spectra: `∑ 1/|λ| < ∞` fails for a Dirac operator in any dimension
`n ≥ 1`. Their role is to show that the hypotheses hold with `η_heat ≠ 0`, and
to fix the sign convention on a case computable by hand: the unpaired eigenvalue
`+1` contributes `∑_j c_j arctan(b_j M) → -π/2`.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology BigOperators
namespace PVEta

/-! ## A sufficient condition: `∑ 1/|λ_k| < ∞` -/

lemma abs_mode_le (x t : ℝ) (hx : x ≠ 0) (ht : 0 < t) : |mode x t| ≤ t⁻¹ * |x|⁻¹ := by
  have hax : 0 < |x| := abs_pos.mpr hx
  have hE : 0 < Real.exp (-t * x ^ 2) := Real.exp_pos _
  have hprod : Real.exp (t * x ^ 2) * Real.exp (-t * x ^ 2) = 1 := by
    rw [← Real.exp_add, show t * x ^ 2 + -t * x ^ 2 = 0 by ring, Real.exp_zero]
  have hle : t * x ^ 2 ≤ Real.exp (t * x ^ 2) := by
    linarith [Real.add_one_le_exp (t * x ^ 2)]
  rw [mode, abs_mul, abs_of_pos hE, ← mul_inv, ← one_div, le_div_iff₀ (mul_pos ht hax)]
  calc |x| * Real.exp (-t * x ^ 2) * (t * |x|)
      = t * (|x| * |x|) * Real.exp (-t * x ^ 2) := by ring
    _ = t * x ^ 2 * Real.exp (-t * x ^ 2) := by rw [abs_mul_abs_self, ← sq]
    _ ≤ Real.exp (t * x ^ 2) * Real.exp (-t * x ^ 2) := mul_le_mul_of_nonneg_right hle hE.le
    _ = 1 := hprod

lemma summable_abs_mode (eigenvalue : ℕ → ℝ) (h0 : ∀ k, eigenvalue k ≠ 0)
    (hinv : Summable fun k => |eigenvalue k|⁻¹) (t : ℝ) (ht : 0 < t) :
    Summable fun k => |mode (eigenvalue k) t| :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun k => abs_mode_le (eigenvalue k) t (h0 k) ht) (hinv.mul_left t⁻¹)

lemma aestronglyMeasurable_absHeatTrace (eigenvalue : ℕ → ℝ)
    (hsum : ∀ t, 0 < t → Summable fun k => |mode (eigenvalue k) t|) :
    AEStronglyMeasurable (absHeatTrace eigenvalue) heatMeasure := by
  apply aestronglyMeasurable_of_tendsto_ae (u := atTop)
    (f := fun n t => ∑ k ∈ Finset.range n, |mode (eigenvalue k) t|)
  · intro n
    exact (Finset.measurable_sum _ (fun k _ =>
      continuous_abs.measurable.comp (measurable_mode (eigenvalue k)))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hsum t ht).hasSum.tendsto_sum_nat

/-- `∫_0^∞ |x| e^{-t x²} dt = 1/|x|`. -/
lemma lintegral_abs_mode (x : ℝ) (hx : x ≠ 0) :
    ∫⁻ t, ENNReal.ofReal |mode x t| ∂heatMeasure = ENNReal.ofReal |x|⁻¹ := by
  have hpos : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hint : Integrable (fun t : ℝ => |x| * Real.exp (-(x ^ 2) * t)) heatMeasure :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hpos) 0).const_mul |x|
  have heq : ∀ t, |mode x t| = |x| * Real.exp (-(x ^ 2) * t) := by
    intro t
    rw [mode, abs_mul, abs_of_pos (Real.exp_pos _)]
    congr 2
    ring
  simp_rw [heq]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun t => mul_nonneg (abs_nonneg x) (Real.exp_pos _).le)]
  congr 1
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hpos) 0]
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
  rw [← sq_abs x, one_div, pow_two, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (abs_ne_zero.mpr hx), one_mul]

lemma integrable_absHeatTrace (eigenvalue : ℕ → ℝ) (h0 : ∀ k, eigenvalue k ≠ 0)
    (hinv : Summable fun k => |eigenvalue k|⁻¹) :
    Integrable (absHeatTrace eigenvalue) heatMeasure := by
  have hsum := summable_abs_mode eigenvalue h0 hinv
  have hnn : 0 ≤ᵐ[heatMeasure] absHeatTrace eigenvalue :=
    Filter.Eventually.of_forall fun t =>
      (tsum_nonneg fun k => abs_nonneg (mode (eigenvalue k) t) : 0 ≤ absHeatTrace eigenvalue t)
  refine ⟨aestronglyMeasurable_absHeatTrace eigenvalue hsum, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hnn]
  have hcongr : (fun t => ENNReal.ofReal (absHeatTrace eigenvalue t)) =ᵐ[heatMeasure]
      fun t => ∑' k, ENNReal.ofReal |mode (eigenvalue k) t| := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) (hsum t ht)
  have hmeas : ∀ k, AEMeasurable (fun t => ENNReal.ofReal |mode (eigenvalue k) t|)
      heatMeasure := fun k =>
    (ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp (measurable_mode (eigenvalue k)))).aemeasurable
  rw [lintegral_congr_ae hcongr, lintegral_tsum hmeas,
    tsum_congr fun k => lintegral_abs_mode (eigenvalue k) (h0 k),
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ => inv_nonneg.mpr (abs_nonneg _)) hinv]
  exact ENNReal.ofReal_lt_top

/-- `0 ≤ cutoff t a ≤ a` for `t ≥ 0`, `a ≥ 0`, since the integrand is at most one. -/
lemma cutoff_le_self (t a : ℝ) (ht : 0 ≤ t) (ha : 0 ≤ a) : cutoff t a ≤ a := by
  have hc : Continuous (fun u : ℝ => Real.exp (-t * u ^ 2)) := by fun_prop
  rw [cutoff, ← intervalIntegral.integral_of_le ha]
  calc ∫ u in (0 : ℝ)..a, Real.exp (-t * u ^ 2)
      ≤ ∫ u in (0 : ℝ)..a, (1 : ℝ) := by
        apply intervalIntegral.integral_mono_on ha (hc.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _)
        intro u _
        exact (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg ht (sq_nonneg u)])).trans_eq
          Real.exp_zero
    _ = a := by simp

lemma Regulator.abs_kernel_le (R : Regulator) (M t : ℝ) (hM : 0 ≤ M) (ht : 0 ≤ t) :
    |R.kernel M t| ≤ ∑ j, |R.weight j| * (R.scale j * M) := by
  unfold Regulator.kernel
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (cutoff_nonneg _ _)]
  exact mul_le_mul_of_nonneg_left
    (cutoff_le_self t _ ht (mul_nonneg (R.scale_pos j).le hM)) (abs_nonneg _)

theorem Regulator.absolute_integrable_of_summable_inv (R : Regulator) (eigenvalue : ℕ → ℝ)
    (h0 : ∀ k, eigenvalue k ≠ 0) (hinv : Summable fun k => |eigenvalue k|⁻¹)
    (M : ℝ) (hM : 0 < M) :
    Integrable (fun t => |R.kernel M t| * absHeatTrace eigenvalue t) heatMeasure := by
  have hA := integrable_absHeatTrace eigenvalue h0 hinv
  refine (hA.const_mul (∑ j, |R.weight j| * (R.scale j * M))).mono' ?_ ?_
  · exact (continuous_abs.measurable.comp (R.measurable_kernel M)).aestronglyMeasurable.mul
      hA.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hAt : 0 ≤ absHeatTrace eigenvalue t := tsum_nonneg fun _ => abs_nonneg _
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hAt]
    exact mul_le_mul_of_nonneg_right
      (R.abs_kernel_le M t hM.le (Set.mem_Ioi.mp ht).le) hAt

/-- Under `∑ 1/|λ_k| < ∞`, only the eta-integrability hypothesis remains. -/
theorem spectralHypotheses_of_summable_inv (R : Regulator) (eigenvalue : ℕ → ℝ)
    (h0 : ∀ k, eigenvalue k ≠ 0) (hinv : Summable fun k => |eigenvalue k|⁻¹)
    (heta : Integrable (fun t => heatWeight t * |heatTrace eigenvalue t|) heatMeasure) :
    SpectralHypotheses eigenvalue R.kernel where
  nonzero := h0
  heat_summable := summable_abs_mode eigenvalue h0 hinv
  absolute_integrable := R.absolute_integrable_of_summable_inv eigenvalue h0 hinv
  eta_integrable := heta

/-! ## The symmetric spectrum `{±2^(m+1)}` -/

/-- Index `2m ↦ 2^(m+1)` and `2m+1 ↦ -2^(m+1)`. -/
def pairedSpectrum (k : ℕ) : ℝ :=
  if k % 2 = 0 then 2 ^ (k / 2 + 1) else -2 ^ (k / 2 + 1)

/-- The involution `2m ↔ 2m+1`. -/
def pairIndex (k : ℕ) : ℕ := if k % 2 = 0 then k + 1 else k - 1

lemma pairIndex_involutive : Function.Involutive pairIndex := by
  intro k
  unfold pairIndex
  split_ifs <;> omega

def pairSwap : Equiv.Perm ℕ := pairIndex_involutive.toPerm pairIndex

lemma pairedSpectrum_pairSwap (k : ℕ) : pairedSpectrum (pairSwap k) = -pairedSpectrum k := by
  show pairedSpectrum (pairIndex k) = -pairedSpectrum k
  unfold pairedSpectrum pairIndex
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    have h2 : (k + 1) / 2 = k / 2 := by omega
    simp only [if_pos hk, if_neg h1, h2]
  · have hk0 : k % 2 ≠ 0 := by omega
    have h1 : (k - 1) % 2 = 0 := by omega
    have h2 : (k - 1) / 2 = k / 2 := by omega
    simp only [if_neg hk0, if_pos h1, h2, neg_neg]

lemma abs_pairedSpectrum (k : ℕ) : |pairedSpectrum k| = 2 ^ (k / 2 + 1) := by
  unfold pairedSpectrum
  split_ifs <;> simp

lemma pairedSpectrum_ne_zero (k : ℕ) : pairedSpectrum k ≠ 0 :=
  abs_pos.mp (by rw [abs_pairedSpectrum]; positivity)

lemma summable_inv_abs_pairedSpectrum : Summable fun k => |pairedSpectrum k|⁻¹ := by
  have hg : Summable fun m : ℕ => ((2 : ℝ) ^ (m + 1))⁻¹ := by
    refine (summable_geometric_two.mul_left (1 / 2 : ℝ)).congr fun m => ?_
    rw [one_div, inv_pow, ← mul_inv, ← pow_succ']
  apply Summable.even_add_odd
  · refine hg.congr fun m => ?_
    rw [abs_pairedSpectrum, show 2 * m / 2 = m by omega]
  · refine hg.congr fun m => ?_
    rw [abs_pairedSpectrum, show (2 * m + 1) / 2 = m by omega]

theorem pairedSpectrum_hypotheses (R : Regulator) :
    SpectralHypotheses pairedSpectrum R.kernel := by
  refine spectralHypotheses_of_summable_inv R pairedSpectrum pairedSpectrum_ne_zero
    summable_inv_abs_pairedSpectrum ?_
  simp only [heatTrace_eq_zero_of_symmetric pairedSpectrum pairSwap pairedSpectrum_pairSwap,
    abs_zero, mul_zero]
  exact integrable_zero _ _ _

/-! ## One unpaired eigenvalue: `{1} ∪ {±2^(m+1)}` -/

def shiftedSpectrum : ℕ → ℝ
  | 0 => 1
  | k + 1 => pairedSpectrum k

lemma shiftedSpectrum_ne_zero : ∀ k, shiftedSpectrum k ≠ 0
  | 0 => one_ne_zero
  | k + 1 => pairedSpectrum_ne_zero k

lemma summable_inv_abs_shiftedSpectrum : Summable fun k => |shiftedSpectrum k|⁻¹ :=
  (summable_nat_add_iff 1).mp summable_inv_abs_pairedSpectrum

/-- For `t > 0` the heat trace is `e^{-t}`: the pairs cancel. -/
lemma heatTrace_shiftedSpectrum (t : ℝ) (ht : 0 < t) :
    heatTrace shiftedSpectrum t = Real.exp (-t) := by
  have hs : Summable fun k => mode (shiftedSpectrum k) t :=
    (summable_abs_mode shiftedSpectrum shiftedSpectrum_ne_zero
      summable_inv_abs_shiftedSpectrum t ht).of_abs
  have h0 : ∑' k, mode (shiftedSpectrum (k + 1)) t = 0 :=
    heatTrace_eq_zero_of_symmetric pairedSpectrum pairSwap pairedSpectrum_pairSwap t
  unfold heatTrace
  rw [hs.tsum_eq_zero_add, h0, add_zero]
  simp [mode, shiftedSpectrum]

lemma heatEta_integrand_shifted :
    (fun t => heatWeight t * heatTrace shiftedSpectrum t) =ᵐ[heatMeasure]
      fun t => Real.exp (-t) * t ^ ((1 / 2 : ℝ) - 1) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  rw [heatTrace_shiftedSpectrum t ht', heatWeight, Real.sqrt_eq_rpow,
    show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.rpow_neg ht'.le]
  ring

lemma integrable_eta_shifted :
    Integrable (fun t => heatWeight t * |heatTrace shiftedSpectrum t|) heatMeasure := by
  have hG : Integrable (fun t : ℝ => Real.exp (-t) * t ^ ((1 / 2 : ℝ) - 1)) heatMeasure :=
    Real.GammaIntegral_convergent (by norm_num)
  refine hG.congr ?_
  filter_upwards [heatEta_integrand_shifted, ae_restrict_mem measurableSet_Ioi] with t h ht
  have ht' : 0 < t := ht
  rw [← h, heatTrace_shiftedSpectrum t ht', abs_of_pos (Real.exp_pos _)]

/-- `η_heat = Γ(1/2)/√π = 1`. -/
theorem etaHeat_shiftedSpectrum : etaHeat shiftedSpectrum = 1 := by
  have hΓ : Real.Gamma (1 / 2) =
      ∫ t in Ioi 0, Real.exp (-t) * t ^ ((1 / 2 : ℝ) - 1) :=
    Real.Gamma_eq_integral (by norm_num)
  unfold etaHeat
  rw [integral_congr_ae heatEta_integrand_shifted, ← hΓ, Real.Gamma_one_half_eq]
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne'

theorem shiftedSpectrum_hypotheses (R : Regulator) :
    SpectralHypotheses shiftedSpectrum R.kernel :=
  spectralHypotheses_of_summable_inv R shiftedSpectrum shiftedSpectrum_ne_zero
    summable_inv_abs_shiftedSpectrum integrable_eta_shifted

/-! ## Consequences of the main theorem for `orderFour` -/

lemma orderFour_weight_int (j : Fin 4) :
    orderFour.weight j = (((![-4, 6, -4, 1] : Fin 4 → ℤ) j : ℤ) : ℝ) := by
  fin_cases j <;> simp [orderFour]

/-- Symmetric spectrum: the normalized PV product tends to `1`. -/
theorem orderFour_pairedSpectrum_phase :
    Tendsto (fun M : ℝ =>
        ∏' k, normalize (groupedFactor orderFour ![-4, 6, -4, 1] M (pairedSpectrum k)))
      atTop (𝓝 1) := by
  have h := orderFour.tendsto_normalized_product ![-4, 6, -4, 1] orderFour_weight_int
    pairedSpectrum (pairedSpectrum_hypotheses orderFour)
  rwa [etaHeat_eq_zero_of_symmetric pairedSpectrum pairSwap pairedSpectrum_pairSwap, mul_zero,
    unitPhase, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h

/-- One unpaired eigenvalue `+1`: the normalized PV product tends to `exp(-iπ/2)`. -/
theorem orderFour_shiftedSpectrum_phase :
    Tendsto (fun M : ℝ =>
        ∏' k, normalize (groupedFactor orderFour ![-4, 6, -4, 1] M (shiftedSpectrum k)))
      atTop (𝓝 (unitPhase (-(Real.pi / 2)))) := by
  have h := orderFour.tendsto_normalized_product ![-4, 6, -4, 1] orderFour_weight_int
    shiftedSpectrum (shiftedSpectrum_hypotheses orderFour)
  rwa [etaHeat_shiftedSpectrum, mul_one] at h

end PVEta
