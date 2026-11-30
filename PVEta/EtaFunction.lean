import PVEta.BinomialMoments
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# The spectral eta function and `η_heat` (Lemma 2.2)

The spectral eta function (2.2) is `η(s) = ∑_k sgn(λ_k) |λ_k|^{-s}`, written here as
`∑_k λ_k (λ_k²)^{-(s+1)/2}`. Its Mellin representation (2.7) is
`Γ((s+1)/2)⁻¹ ∫_0^∞ t^{(s-1)/2} T(t) dt`.

Under Weyl-type summability `∑|λ_k|^{-s₀} < ∞` the two agree for `Re s > s₀`. Under a
Bismut–Freed-type bound `|T(t)| ≤ C t^α` on `(0, 1]` the Mellin representation is
holomorphic for `Re s > -1 - 2α`. For `α = 1/2` this is the half-plane `Re s > -2`
of Lemma 2.2. Its value at `0` is `η_heat`, equation (2.6). Any holomorphic
continuation of the series to that half-plane takes the same value at `0`.
-/
noncomputable section
open MeasureTheory Filter Set Asymptotics
open scoped Topology BigOperators
namespace PVEta

/-- The spectral eta function `∑_k λ_k (λ_k²)^{-(s+1)/2} = ∑_k sgn(λ_k) |λ_k|^{-s}`. -/
def etaSeries (ev : ℕ → ℝ) (s : ℂ) : ℂ :=
  ∑' k, (ev k : ℂ) * (((ev k ^ 2 : ℝ)) : ℂ) ^ (-((s + 1) / 2))

/-- The Mellin representation `Γ((s+1)/2)⁻¹ ∫_0^∞ t^{(s-1)/2} T(t) dt`, equation (2.7). -/
def etaMellin (ev : ℕ → ℝ) (s : ℂ) : ℂ :=
  (Complex.Gamma ((s + 1) / 2))⁻¹ * mellin (fun t => (heatTrace ev t : ℂ)) ((s + 1) / 2)

/-- For real `s` each term of `etaSeries` is `sgn(λ) |λ|^{-s}`, with `sgn(λ) = λ/|λ|`. -/
lemma etaSeries_term_ofReal (x : ℝ) (hx : x ≠ 0) (s : ℝ) :
    (x : ℂ) * (((x ^ 2 : ℝ)) : ℂ) ^ (-(((s : ℂ) + 1) / 2)) =
      ((x / |x| * |x| ^ (-s) : ℝ) : ℂ) := by
  have hax : 0 < |x| := abs_pos.mpr hx
  rw [show -(((s : ℂ) + 1) / 2) = ((-((s + 1) / 2) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (sq_nonneg x), ← Complex.ofReal_mul]
  congr 1
  rw [← sq_abs x, ← Real.rpow_natCast, ← Real.rpow_mul hax.le,
    show ((2 : ℕ) : ℝ) * -((s + 1) / 2) = -s + -1 by push_cast; ring,
    Real.rpow_add hax, Real.rpow_neg_one]
  rw [div_eq_mul_inv]
  ring

/-! ## Summability for larger exponents -/

lemma summable_rpow_inv_of_le (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0) (s0 σ : ℝ) (hs0 : 0 < s0)
    (hσ : s0 ≤ σ) (hW : Summable fun k => (|ev k| ^ s0)⁻¹) :
    Summable fun k => (|ev k| ^ σ)⁻¹ := by
  obtain ⟨K, hK⟩ :=
    Filter.eventually_atTop.mp (hW.tendsto_atTop_zero.eventually (gt_mem_nhds one_pos))
  rw [← summable_nat_add_iff K]
  refine Summable.of_nonneg_of_le (fun k => inv_nonneg.mpr (Real.rpow_nonneg (abs_nonneg _) _))
    (fun k => ?_) ((summable_nat_add_iff K).mpr hW)
  have hk := hK (k + K) (Nat.le_add_left K k)
  have hpos : 0 < |ev (k + K)| := abs_pos.mpr (h0 _)
  rw [← Real.rpow_neg hpos.le] at hk
  have h1 : 1 ≤ |ev (k + K)| := by
    by_contra hlt
    push_neg at hlt
    have := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hpos hlt.le (by linarith : -s0 ≤ 0)
    linarith
  rw [← Real.rpow_neg hpos.le, ← Real.rpow_neg hpos.le]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)

/-! ## One eigenvalue: the Gamma integral -/

/-- `∫_0^∞ t^{w-1} λ e^{-tλ²} dt = Γ(w) λ (λ²)^{-w}`. -/
lemma integral_cpow_mul_mode (x : ℝ) (hx : x ≠ 0) (w : ℂ) (hw : 0 < w.re) :
    ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (w - 1) * ((mode x t : ℝ) : ℂ) =
      Complex.Gamma w * ((x : ℂ) * (((x ^ 2 : ℝ)) : ℂ) ^ (-w)) := by
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hpt : ∀ t : ℝ, (t : ℂ) ^ (w - 1) * ((mode x t : ℝ) : ℂ) =
      (x : ℂ) * ((t : ℂ) ^ (w - 1) * Complex.exp (-(((x ^ 2 : ℝ) : ℂ) * t))) := by
    intro t
    have he : Complex.exp (-(((x ^ 2 : ℝ) : ℂ) * t)) = ((Real.exp (-t * x ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    rw [he, mode, Complex.ofReal_mul]
    ring
  simp_rw [hpt]
  rw [integral_const_mul, Complex.integral_cpow_mul_exp_neg_mul_Ioi hw hx2]
  simp only [one_div, Complex.ofReal_inv]
  rw [Complex.inv_cpow (((x ^ 2 : ℝ)) : ℂ) w
      (by rw [Complex.arg_ofReal_of_nonneg hx2.le]; exact Real.pi_pos.ne),
    ← Complex.cpow_neg]
  ring

/-- `∫_0^∞ ‖t^{w-1} λ e^{-tλ²}‖ dt = Γ(Re w) |λ| (1/λ²)^{Re w}`. -/
lemma integral_norm_cpow_mul_mode (x : ℝ) (hx : x ≠ 0) (w : ℂ) (hw : 0 < w.re) :
    ∫ t : ℝ in Ioi 0, ‖(t : ℂ) ^ (w - 1) * ((mode x t : ℝ) : ℂ)‖ =
      Real.Gamma w.re * (|x| * (1 / x ^ 2) ^ w.re) := by
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hcongr : (fun t : ℝ => ‖(t : ℂ) ^ (w - 1) * ((mode x t : ℝ) : ℂ)‖)
      =ᵐ[volume.restrict (Ioi 0)] fun t => |x| * (t ^ (w.re - 1) * Real.exp (-(x ^ 2 * t))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_real, Real.norm_eq_abs,
      mode, abs_mul, abs_of_pos (Real.exp_pos _), Complex.sub_re, Complex.one_re,
      show -t * x ^ 2 = -(x ^ 2 * t) by ring]
    ring
  rw [integral_congr_ae hcongr, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi hw hx2]
  ring

lemma abs_mul_one_div_sq_rpow (x σ : ℝ) (hx : x ≠ 0) :
    |x| * (1 / x ^ 2) ^ σ = (|x| ^ (2 * σ - 1))⁻¹ := by
  have hax : 0 < |x| := abs_pos.mpr hx
  rw [← sq_abs x, one_div, Real.inv_rpow (sq_nonneg _), ← Real.rpow_natCast,
    ← Real.rpow_mul hax.le, Real.rpow_sub hax, Real.rpow_one, inv_div, div_eq_mul_inv]
  norm_num

/-! ## The series equals the Mellin representation for `Re s > s₀` -/

theorem etaMellin_eq_etaSeries (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0)
    (s0 : ℝ) (hs0 : 0 < s0) (hW : Summable fun k => (|ev k| ^ s0)⁻¹)
    (s : ℂ) (hs : s0 < s.re) : etaMellin ev s = etaSeries ev s := by
  have hre : ((s + 1) / 2).re = (s.re + 1) / 2 := by simp
  have hw0 : 0 < ((s + 1) / 2).re := by rw [hre]; linarith
  have hΓ : Complex.Gamma ((s + 1) / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hw0
  have hσ := summable_rpow_inv_of_le ev h0 s0 s.re hs0 hs.le hW
  have hre' : 2 * ((s + 1) / 2).re - 1 = s.re := by rw [hre]; ring
  have hFint : ∀ k, Integrable
      (fun t : ℝ => (t : ℂ) ^ ((s + 1) / 2 - 1) * ((mode (ev k) t : ℝ) : ℂ))
      (volume.restrict (Ioi 0)) := by
    intro k
    refine Integrable.of_integral_ne_zero ?_
    rw [integral_cpow_mul_mode (ev k) (h0 k) _ hw0]
    have hx2 : (((ev k ^ 2 : ℝ)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (h0 k))
    refine mul_ne_zero hΓ (mul_ne_zero (Complex.ofReal_ne_zero.mpr (h0 k)) ?_)
    rw [Complex.cpow_def_of_ne_zero hx2]
    exact Complex.exp_ne_zero _
  have hFsum : Summable fun k => ∫ t : ℝ in Ioi 0,
      ‖(t : ℂ) ^ ((s + 1) / 2 - 1) * ((mode (ev k) t : ℝ) : ℂ)‖ :=
    (hσ.mul_left (Real.Gamma ((s + 1) / 2).re)).congr fun k => by
      rw [integral_norm_cpow_mul_mode (ev k) (h0 k) _ hw0,
        abs_mul_one_div_sq_rpow (ev k) _ (h0 k), hre']
  have hswap := integral_tsum_of_summable_integral_norm hFint hFsum
  have hmel : mellin (fun t => (heatTrace ev t : ℂ)) ((s + 1) / 2) =
      ∫ t : ℝ in Ioi 0, ∑' k, (t : ℂ) ^ ((s + 1) / 2 - 1) * ((mode (ev k) t : ℝ) : ℂ) := by
    rw [mellin]
    refine integral_congr_ae ?_
    filter_upwards with t
    simp only [heatTrace, smul_eq_mul, Complex.ofReal_tsum, tsum_mul_left]
  unfold etaMellin etaSeries
  rw [hmel, ← hswap,
    tsum_congr fun k => integral_cpow_mul_mode (ev k) (h0 k) _ hw0, tsum_mul_left,
    ← mul_assoc, inv_mul_cancel₀ hΓ, one_mul]

/-! ## Holomorphy of the Mellin representation and its value at zero -/

lemma integrableOn_Ioi_of_rpow_bounds (f : ℝ → ℝ) (t0 : ℝ) (ht0 : 0 < t0)
    (hf : AEStronglyMeasurable f heatMeasure)
    (C1 β1 : ℝ) (hβ1 : -1 < β1) (h1 : ∀ t, 0 < t → t ≤ t0 → |f t| ≤ C1 * t ^ β1)
    (C2 β2 : ℝ) (hβ2 : β2 < -1) (h2 : ∀ t, t0 < t → |f t| ≤ C2 * t ^ β2) :
    IntegrableOn f (Ioi 0) := by
  have hG1 : IntegrableOn (fun t : ℝ => C1 * t ^ β1) (Ioc 0 t0) :=
    Integrable.const_mul ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht0.le).mp
      (intervalIntegral.intervalIntegrable_rpow' hβ1)) C1
  have hG2 : IntegrableOn (fun t : ℝ => C2 * t ^ β2) (Ioi t0) :=
    Integrable.const_mul (integrableOn_Ioi_rpow_of_lt hβ2 ht0) C2
  have hp1 : IntegrableOn f (Ioc 0 t0) := by
    refine Integrable.mono' hG1 (hf.mono_set Set.Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs]
    exact h1 t ht.1 ht.2
  have hp2 : IntegrableOn f (Ioi t0) := by
    refine Integrable.mono' hG2 (hf.mono_set (Set.Ioi_subset_Ioi ht0.le)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs]
    exact h2 t ht
  have h := hp1.union hp2
  rw [Set.Ioc_union_Ioi_eq_Ioi ht0.le] at h
  exact h

theorem etaMellin_differentiableAt (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0)
    (s0 : ℝ) (hs0 : 0 < s0) (hW : Summable fun k => (|ev k| ^ s0)⁻¹)
    (C α : ℝ) (hα : -(1 / 2) < α)
    (hBF : ∀ t, 0 < t → t ≤ 1 → |heatTrace ev t| ≤ C * t ^ α)
    (s : ℂ) (hs : -1 - 2 * α < s.re) :
    DifferentiableAt ℂ (etaMellin ev) s := by
  set σ := max (max s0 2) (s.re + 1) with hσdef
  have hσ0 : s0 ≤ σ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hσ2 : 2 ≤ σ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hσs : s.re + 1 ≤ σ := le_max_right _ _
  have hWσ := summable_rpow_inv_of_le ev h0 s0 σ hs0 hσ0 hW
  obtain ⟨a, hsa⟩ : ∃ a : ℝ, 1 + σ = 2 * a := ⟨(1 + σ) / 2, by ring⟩
  have ha : 0 < a := by linarith
  have hsum := summable_abs_mode_of_rpow ev h0 σ a ha hsa hWσ
  have hA := absHeatTrace_le_rpow ev h0 σ a ha hsa hWσ
  set Z := ∑' k, (|ev k| ^ σ)⁻¹ with hZ
  have hT : ∀ t, 0 < t → |heatTrace ev t| ≤ a ^ a * Z * t ^ (-a) := by
    intro t ht
    rw [Real.rpow_neg ht.le]
    calc |heatTrace ev t| ≤ absHeatTrace ev t := abs_heatTrace_le ev hsum t ht
      _ ≤ a ^ a * (t ^ a)⁻¹ * Z := hA t ht
      _ = a ^ a * Z * (t ^ a)⁻¹ := by ring
  have hint : IntegrableOn (heatTrace ev) (Ioi 0) :=
    integrableOn_Ioi_of_rpow_bounds (heatTrace ev) 1 one_pos
      (aestronglyMeasurable_heatTrace_of_summable ev hsum) C α (by linarith) hBF
      (a ^ a * Z) (-a) (by linarith) fun t ht => hT t (one_pos.trans ht)
  have hintC : IntegrableOn (fun t => (heatTrace ev t : ℂ)) (Ioi 0) := Integrable.ofReal hint
  have htop : (fun t => (heatTrace ev t : ℂ)) =O[atTop] (fun t : ℝ => t ^ (-a)) := by
    refine IsBigO.of_bound (a ^ a * Z) ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg ht.le _)]
    exact hT t ht
  have hbot : (fun t => (heatTrace ev t : ℂ)) =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(-α))) := by
    refine IsBigO.of_bound C ?_
    filter_upwards [inter_mem_nhdsWithin (Ioi (0 : ℝ)) (Iio_mem_nhds one_pos)] with t ht
    rw [neg_neg, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    exact hBF t ht.1 (le_of_lt ht.2)
  have hre : ((s + 1) / 2).re = (s.re + 1) / 2 := by simp
  have hmel : DifferentiableAt ℂ (mellin (fun t => (heatTrace ev t : ℂ))) ((s + 1) / 2) :=
    mellin_differentiableAt_of_isBigO_rpow hintC.locallyIntegrableOn htop
      (by rw [hre]; linarith) hbot (by rw [hre]; linarith)
  have hlin : DifferentiableAt ℂ (fun s : ℂ => (s + 1) / 2) s := by fun_prop
  have h1 := DifferentiableAt.comp (g := mellin (fun t => (heatTrace ev t : ℂ)))
    (f := fun z : ℂ => (z + 1) / 2) s hmel hlin
  have h2 := DifferentiableAt.comp (g := fun z : ℂ => (Complex.Gamma z)⁻¹)
    (f := fun z : ℂ => (z + 1) / 2) s (Complex.differentiable_one_div_Gamma _) hlin
  exact h2.mul h1

theorem etaMellin_differentiableOn (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0)
    (s0 : ℝ) (hs0 : 0 < s0) (hW : Summable fun k => (|ev k| ^ s0)⁻¹)
    (C α : ℝ) (hα : -(1 / 2) < α)
    (hBF : ∀ t, 0 < t → t ≤ 1 → |heatTrace ev t| ≤ C * t ^ α) :
    DifferentiableOn ℂ (etaMellin ev) {s : ℂ | -1 - 2 * α < s.re} := fun s hs =>
  (etaMellin_differentiableAt ev h0 s0 hs0 hW C α hα hBF s hs).differentiableWithinAt

/-- At `s = 0` the Mellin representation is `π^{-1/2} ∫_0^∞ t^{-1/2} T(t) dt = η_heat`. -/
theorem etaMellin_zero (ev : ℕ → ℝ) : etaMellin ev 0 = (etaHeat ev : ℂ) := by
  have hΓ : Complex.Gamma (1 / 2) = (Real.sqrt Real.pi : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.Gamma_ofReal,
      Real.Gamma_one_half_eq]
  have hint : mellin (fun t => (heatTrace ev t : ℂ)) (1 / 2) =
      ((∫ t, heatWeight t * heatTrace ev t ∂heatMeasure : ℝ) : ℂ) := by
    rw [mellin, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    rw [smul_eq_mul, show (1 / 2 : ℂ) - 1 = ((-(1 / 2) : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow ht'.le, heatWeight, Real.sqrt_eq_rpow, ← Real.rpow_neg ht'.le,
      Complex.ofReal_mul]
  unfold etaMellin etaHeat
  rw [zero_add, hΓ, hint, Complex.ofReal_mul, Complex.ofReal_inv]

/-! ## Lemma 2.2 -/

/-- **Lemma 2.2.** The Mellin representation is a holomorphic continuation of the
eta series from `Re s > s₀` to `Re s > -1 - 2α`, and its value at `0` is `η_heat`. -/
theorem etaSeries_continuation (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0)
    (s0 : ℝ) (hs0 : 0 < s0) (hW : Summable fun k => (|ev k| ^ s0)⁻¹)
    (C α : ℝ) (hα : -(1 / 2) < α)
    (hBF : ∀ t, 0 < t → t ≤ 1 → |heatTrace ev t| ≤ C * t ^ α) :
    DifferentiableOn ℂ (etaMellin ev) {s : ℂ | -1 - 2 * α < s.re} ∧
      (∀ s : ℂ, s0 < s.re → etaMellin ev s = etaSeries ev s) ∧
      etaMellin ev 0 = etaHeat ev :=
  ⟨etaMellin_differentiableOn ev h0 s0 hs0 hW C α hα hBF,
    fun s hs => etaMellin_eq_etaSeries ev h0 s0 hs0 hW s hs, etaMellin_zero ev⟩

/-- **`η_D(0) = η_heat`.** Every holomorphic continuation of the eta series to
`Re s > -1 - 2α` takes the value `η_heat` at `0`. -/
theorem eq_etaHeat_of_continuation (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0)
    (s0 : ℝ) (hs0 : 0 < s0) (hW : Summable fun k => (|ev k| ^ s0)⁻¹)
    (C α : ℝ) (hα : -(1 / 2) < α)
    (hBF : ∀ t, 0 < t → t ≤ 1 → |heatTrace ev t| ≤ C * t ^ α)
    (G : ℂ → ℂ) (hG : DifferentiableOn ℂ G {s : ℂ | -1 - 2 * α < s.re})
    (hGs : ∀ s : ℂ, s0 < s.re → G s = etaSeries ev s) :
    G 0 = etaHeat ev := by
  have hU : IsOpen {s : ℂ | -1 - 2 * α < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected {s : ℂ | -1 - 2 * α < s.re} :=
    (convex_halfSpace_re_gt _).isPreconnected
  have hF := etaMellin_differentiableOn ev h0 s0 hs0 hW C α hα hBF
  have hz : ((s0 + 1 : ℝ) : ℂ) ∈ {s : ℂ | -1 - 2 * α < s.re} := by
    simp only [Set.mem_setOf_eq, Complex.ofReal_re]
    linarith
  have hV : IsOpen {s : ℂ | s0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hzV : ((s0 + 1 : ℝ) : ℂ) ∈ {s : ℂ | s0 < s.re} := by
    simp only [Set.mem_setOf_eq, Complex.ofReal_re]
    linarith
  have hev : G =ᶠ[𝓝 ((s0 + 1 : ℝ) : ℂ)] etaMellin ev := by
    filter_upwards [hV.mem_nhds hzV] with s hs
    rw [hGs s hs, etaMellin_eq_etaSeries ev h0 s0 hs0 hW s hs]
  have heq := (hG.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
    (hF.analyticOnNhd hU) hUc hz hev
  have h0U : (0 : ℂ) ∈ {s : ℂ | -1 - 2 * α < s.re} := by
    simp only [Set.mem_setOf_eq, Complex.zero_re]
    linarith
  rw [heq h0U, etaMellin_zero]

/-- **Theorem 3.1, phase part, with `η_D(0)`.** For the binomial regulator of even
order `2r`, if `∑|λ_k|^{-s₀} < ∞` with `0 < s₀ < 2r + 1` and `|T(t)| ≤ C t^α` on
`(0, 1]` with `α > -1/2`, then for every holomorphic continuation `G` of the eta
series to `Re s > -1 - 2α`, the value `G 0` is real and the normalized PV product
tends to `exp(-iπ G(0)/2)`. -/
theorem binomialRegulator_tendsto_spectralEta (r : ℕ) (hr : 0 < r)
    (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0)
    (s0 : ℝ) (hs0 : 0 < s0) (hsr : s0 < 2 * (r : ℝ) + 1)
    (hW : Summable fun k => (|ev k| ^ s0)⁻¹)
    (C α : ℝ) (hα : -(1 / 2) < α)
    (hBF : ∀ t, 0 < t → t ≤ 1 → |heatTrace ev t| ≤ C * t ^ α)
    (G : ℂ → ℂ) (hG : DifferentiableOn ℂ G {s : ℂ | -1 - 2 * α < s.re})
    (hGs : ∀ s : ℂ, s0 < s.re → G s = etaSeries ev s) :
    ∃ η : ℝ, G 0 = η ∧
      Tendsto (fun M : ℝ => ∏' k, normalize (groupedFactor (binomialRegulator (2 * r) (by omega))
          (fun j => coefficient (2 * r) (j.val + 1)) M (ev k))) atTop
        (𝓝 (unitPhase (-(Real.pi / 2) * η))) :=
  ⟨etaHeat ev, eq_etaHeat_of_continuation ev h0 s0 hs0 hW C α hα hBF G hG hGs,
    binomialRegulator_tendsto_of_weyl_bf r hr ev h0 s0 hs0 hsr hW C α hα hBF⟩

end PVEta
