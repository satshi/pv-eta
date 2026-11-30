import PVEta.Pfaffian

/-!
# Massless determinants with the kernel omitted (Proposition 5.2)

If `D` has `h` zero modes, the primed product `Z'_M` runs over the nonzero eigenvalues.
Its phase is covered by the main theorem. For the modulus, write the heat expansion of
`K(t) = Tr e^{-tD²} = h + ∑_{λ ≠ 0} e^{-tλ²}` as
`Q̃(t) = K(t) - h - S(t) + h 1_{(0,1]}(t)`, with `S(t) = ∑_m a_m t^{-(m+1/2)}`. Then
`log|Z'_M| = -(1/2) ∫ B_M Q̃ dt/t + (h/2) ∫_0^1 B_M dt/t`, equation (5.10), and
`∫_0^1 B_M(t) dt/t - 2 log M → β`, equation (5.11), where `B_M(t) = b(M²t)` and
`β = ∫_0^1 b(u) du/u + ∫_1^∞ (b(u) - 1) du/u`. Hence `M^{-h}|Z'_M| → C_N(D)`, (5.9).
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology BigOperators
namespace PVEta

/-- `Q̃(t) = K'(t) - S(t) + h 1_{(0,1]}(t)`, with `K'` the heat trace over the nonzero
eigenvalues. -/
def heatQprimed (ev : ℕ → ℝ) (coef : ℕ → ℝ) (r h : ℕ) (t : ℝ) : ℝ :=
  heatK ev t - heatS coef r t + (Ioc (0 : ℝ) 1).indicator (fun _ => (h : ℝ)) t

/-- The constant `β = ∫_0^1 b(u) du/u + ∫_1^∞ (b(u) - 1) du/u` of (5.11), `b = B_1`. -/
def Regulator.betaConst (R : Regulator) : ℝ :=
  (∫ u in Ioc 0 1, R.heatB 1 u / u) + ∫ u in Ioi 1, (R.heatB 1 u - 1) / u

/-! ## Bounds on `B_M` -/

/-- `|B_M(t)/t| ≤ ∑_j |c_j| (b_j M)²` for `t > 0`. -/
lemma Regulator.abs_modKernel_le_const (R : Regulator) (M t : ℝ) (ht : 0 < t) :
    |R.modKernel M t| ≤ ∑ j, |R.weight j| * (R.scale j * M) ^ 2 := by
  rw [R.modKernel_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have ha0 : 0 ≤ (R.scale j * M) ^ 2 := sq_nonneg _
  have h1 : 0 ≤ 1 - Real.exp (-t * (R.scale j * M) ^ 2) := by
    have : Real.exp (-t * (R.scale j * M) ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  have h2 : 1 - Real.exp (-t * (R.scale j * M) ^ 2) ≤ t * (R.scale j * M) ^ 2 := by
    have := Real.add_one_le_exp (-t * (R.scale j * M) ^ 2)
    linarith
  rw [abs_mul, abs_div, abs_of_nonneg h1, abs_of_pos ht]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [div_le_iff₀ ht]
  linarith

lemma Regulator.heatB_scale (R : Regulator) (M t : ℝ) : R.heatB M t = R.heatB 1 (M ^ 2 * t) := by
  unfold Regulator.heatB
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2
  ring

lemma Regulator.integrableOn_heatB_div (R : Regulator) (M X : ℝ) :
    IntegrableOn (fun t => R.heatB M t / t) (Ioc 0 X) := by
  refine Measure.integrableOn_of_bounded (M := ∑ j, |R.weight j| * (R.scale j * M) ^ 2)
    measure_Ioc_lt_top.ne ((R.measurable_heatB M).div measurable_id).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have h := R.abs_modKernel_le_const M t ht.1
  unfold Regulator.modKernel at h
  rw [neg_div, abs_neg] at h
  rwa [Real.norm_eq_abs]

lemma Regulator.integrableOn_heatB_sub_one (R : Regulator) :
    IntegrableOn (fun u => (R.heatB 1 u - 1) / u) (Ioi 1) := by
  have hg : IntegrableOn (fun u => ∑ j, |R.weight j| * Real.exp (-(R.scale j ^ 2) * u))
      (Ioi 1) :=
    integrable_finset_sum _ fun j _ => Integrable.const_mul
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos (pow_pos (R.scale_pos j) 2)) 1) _
  refine Integrable.mono' hg
    (((R.measurable_heatB 1).sub measurable_const).div measurable_id).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu1 : (1 : ℝ) < u := hu
  have hu0 : 0 < u := one_pos.trans hu1
  have hS : 0 ≤ ∑ j, |R.weight j| * Real.exp (-(R.scale j ^ 2) * u) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hsum : |∑ j, R.weight j * Real.exp (-u * (R.scale j * 1) ^ 2)| ≤
      ∑ j, |R.weight j| * Real.exp (-(R.scale j ^ 2) * u) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    rw [abs_mul, Real.abs_exp]
    congr 2
    ring
  unfold Regulator.heatB
  rw [add_sub_cancel_left, Real.norm_eq_abs, abs_div, abs_of_pos hu0, div_le_iff₀ hu0]
  nlinarith

/-! ## The logarithmic constant (5.11) -/

/-- For `M ≥ 1`, `∫_0^1 B_M dt/t = ∫_0^1 b du/u + ∫_1^{M²} (b - 1) du/u + 2 log M`. -/
theorem Regulator.integral_heatB_div (R : Regulator) (M : ℝ) (hM : 1 ≤ M) :
    (∫ t in Ioc 0 1, R.heatB M t / t) = (∫ u in Ioc 0 1, R.heatB 1 u / u) +
      (∫ u in (1 : ℝ)..M ^ 2, (R.heatB 1 u - 1) / u) + 2 * Real.log M := by
  have hM0 : 0 < M := one_pos.trans_le hM
  have hM2 : 0 < M ^ 2 := pow_pos hM0 2
  have hM21 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have hf : ∀ X, 0 ≤ X → IntervalIntegrable (fun u => R.heatB 1 u / u) volume 0 X := by
    intro X hX
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hX).mpr (R.integrableOn_heatB_div 1 X)
  have hg : IntervalIntegrable (fun u => (R.heatB 1 u - 1) / u) volume 1 (M ^ 2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hM21).mpr
      (R.integrableOn_heatB_sub_one.mono_set Set.Ioc_subset_Ioi_self)
  have hinv : IntervalIntegrable (fun u : ℝ => 1 / u) volume 1 (M ^ 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.div continuousOn_id fun x hx => ?_
    rw [Set.uIcc_of_le hM21] at hx
    exact (one_pos.trans_le hx.1).ne'
  have hf1M : IntervalIntegrable (fun u => R.heatB 1 u / u) volume 1 (M ^ 2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hM21).mpr
      ((R.integrableOn_heatB_div 1 (M ^ 2)).mono_set (Set.Ioc_subset_Ioc_left zero_le_one))
  have hscale : (∫ t in (0 : ℝ)..1, R.heatB M t / t) =
      ∫ u in (0 : ℝ)..M ^ 2, R.heatB 1 u / u := by
    have hpt : (fun t => R.heatB M t / t) =
        fun t => M ^ 2 * ((fun u => R.heatB 1 u / u) (M ^ 2 * t)) := by
      funext t
      show R.heatB M t / t = M ^ 2 * (R.heatB 1 (M ^ 2 * t) / (M ^ 2 * t))
      rw [R.heatB_scale M t, ← mul_div_assoc, mul_div_mul_left _ _ hM2.ne']
    rw [hpt, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun u => R.heatB 1 u / u) hM2.ne', mul_zero,
      mul_one, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hM2.ne', one_mul]
  have hsplit : (∫ u in (1 : ℝ)..M ^ 2, R.heatB 1 u / u) =
      (∫ u in (1 : ℝ)..M ^ 2, (R.heatB 1 u - 1) / u) + ∫ u in (1 : ℝ)..M ^ 2, 1 / u := by
    rw [← intervalIntegral.integral_add hg hinv]
    congr 1
    funext u
    ring
  have hA : (∫ t in Ioc 0 1, R.heatB M t / t) = ∫ t in (0 : ℝ)..1, R.heatB M t / t :=
    (intervalIntegral.integral_of_le zero_le_one).symm
  have hB : (∫ u in Ioc 0 1, R.heatB 1 u / u) = ∫ u in (0 : ℝ)..1, R.heatB 1 u / u :=
    (intervalIntegral.integral_of_le zero_le_one).symm
  have hadj : (∫ u in (0 : ℝ)..1, R.heatB 1 u / u) + (∫ u in (1 : ℝ)..M ^ 2, R.heatB 1 u / u) =
      ∫ u in (0 : ℝ)..M ^ 2, R.heatB 1 u / u :=
    intervalIntegral.integral_add_adjacent_intervals (hf 1 zero_le_one) hf1M
  have hlog : (∫ u in (1 : ℝ)..M ^ 2, 1 / u) = 2 * Real.log M := by
    rw [integral_one_div_of_pos one_pos hM2, div_one, Real.log_pow, Nat.cast_ofNat]
  rw [hA, hB, hscale, ← hadj, hsplit, hlog]
  ring

/-- **Equation (5.11).** `∫_0^1 B_M(t) dt/t - 2 log M → β`. -/
theorem Regulator.tendsto_integral_heatB_div (R : Regulator) :
    Tendsto (fun M : ℝ => (∫ t in Ioc 0 1, R.heatB M t / t) - 2 * Real.log M) atTop
      (𝓝 R.betaConst) := by
  have h := (intervalIntegral_tendsto_integral_Ioi 1 R.integrableOn_heatB_sub_one
    (tendsto_pow_atTop two_ne_zero)).const_add (∫ u in Ioc 0 1, R.heatB 1 u / u)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with M hM
  rw [R.integral_heatB_div M hM]
  ring

/-! ## The primed modulus -/

lemma integral_indicator_Ioc_heat (g : ℝ → ℝ) :
    (∫ t, (Ioc (0 : ℝ) 1).indicator g t ∂heatMeasure) = ∫ t in Ioc 0 1, g t := by
  rw [integral_indicator measurableSet_Ioc]
  unfold heatMeasure
  rw [Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self]

/-- **Equation (5.10).** -/
theorem Regulator.hasSum_logModulus_primed (R : Regulator) (P : ℕ) (hP : 0 < P)
    (hmomE : ∀ q, 0 < q → q < P → ∑ j, R.weight j * R.scale j ^ (2 * q) = 0)
    (r : ℕ) (hrP : r < P) (hmomO : ∀ m ≤ r, ∑ j, R.weight j * R.scale j ^ (2 * m + 1) = 0)
    (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0) (s : ℝ) (hs : 0 < s) (hsP : s < 2 * (P : ℝ))
    (hW : Summable fun k => (|ev k| ^ s)⁻¹) (coef : ℕ → ℝ) (h : ℕ)
    (hQ : Integrable (fun t => t⁻¹ * heatQprimed ev coef r h t) heatMeasure)
    (M : ℝ) (hM : 0 < M) :
    HasSum (fun k => R.logModulus M (ev k))
      (-(1 / 2) * (∫ t, R.heatB M t * (t⁻¹ * heatQprimed ev coef r h t) ∂heatMeasure) +
        (h / 2) * ∫ t in Ioc 0 1, R.heatB M t / t) := by
  have hsum := summable_exp_of_weyl ev h0 s hs hW
  have hL := R.hasSum_logModulus ev h0 hsum M (R.modulus_integrable_of_weyl P hP hmomE ev h0
    s hs hsP hW M)
  have hmom_m : ∀ m ∈ Finset.range (r + 1),
      (∀ q, 0 < q → q ≤ m → ∑ j, R.weight j * R.scale j ^ (2 * q) = 0) := by
    intro m hm q hq0 hq
    exact hmomE q hq0 (by have := Finset.mem_range.mp hm; omega)
  have hmomO' : ∀ m ∈ Finset.range (r + 1),
      ∑ j, R.weight j * R.scale j ^ (2 * m + 1) = 0 :=
    fun m hm => hmomO m (by have := Finset.mem_range.mp hm; omega)
  have hpt : ∀ t, 0 < t → R.heatB M t * (t⁻¹ * heatK ev t) =
      (R.heatB M t * (t⁻¹ * heatQprimed ev coef r h t) +
        ∑ m ∈ Finset.range (r + 1), coef m * (t ^ (-1 - ((m : ℝ) + 1 / 2)) * R.heatB M t)) -
        (Ioc (0 : ℝ) 1).indicator (fun t => (h : ℝ) * (R.heatB M t / t)) t := by
    intro t ht
    have e : ∀ m : ℕ, t ^ (-1 - ((m : ℝ) + 1 / 2)) = t⁻¹ * t ^ (-((m : ℝ) + 1 / 2)) := by
      intro m
      rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_neg_one]
    simp_rw [e]
    have hS : R.heatB M t * (t⁻¹ * heatS coef r t) = ∑ m ∈ Finset.range (r + 1),
        coef m * (t⁻¹ * t ^ (-((m : ℝ) + 1 / 2)) * R.heatB M t) := by
      unfold heatS
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    have hI : (Ioc (0 : ℝ) 1).indicator (fun t => (h : ℝ) * (R.heatB M t / t)) t =
        R.heatB M t * (t⁻¹ * (Ioc (0 : ℝ) 1).indicator (fun _ => (h : ℝ)) t) := by
      by_cases hmem : t ∈ Ioc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
        ring
      · rw [Set.indicator_of_not_mem hmem, Set.indicator_of_not_mem hmem]
        ring
    rw [← hS, hI]
    unfold heatQprimed
    ring
  have hbd : ∀ᵐ t ∂heatMeasure, ‖R.heatB M t‖ ≤ 1 + ∑ j, |R.weight j| := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs]
    exact R.abs_heatB_le M t (le_of_lt ht)
  have hQint : Integrable (fun t => R.heatB M t * (t⁻¹ * heatQprimed ev coef r h t))
      heatMeasure :=
    hQ.bdd_mul' (R.measurable_heatB M).aestronglyMeasurable hbd
  have hmoments : ∀ m ∈ Finset.range (r + 1), Integrable
      (fun t => coef m * (t ^ (-1 - ((m : ℝ) + 1 / 2)) * R.heatB M t)) heatMeasure :=
    fun m hm => Integrable.const_mul
      (R.integral_heatB_rpow M hM m (hmom_m m hm) (hmomO' m hm)).1 (coef m)
  have hind : Integrable
      ((Ioc (0 : ℝ) 1).indicator (fun t => (h : ℝ) * (R.heatB M t / t))) heatMeasure :=
    (IntegrableOn.integrable_indicator (Integrable.const_mul (R.integrableOn_heatB_div M 1)
      (h : ℝ)) measurableSet_Ioc).restrict
  have h1 : Integrable (fun t => R.heatB M t * (t⁻¹ * heatQprimed ev coef r h t) +
      ∑ m ∈ Finset.range (r + 1), coef m * (t ^ (-1 - ((m : ℝ) + 1 / 2)) * R.heatB M t))
      heatMeasure :=
    hQint.add (integrable_finset_sum _ hmoments)
  have hval : (∫ t, R.heatB M t * (t⁻¹ * heatK ev t) ∂heatMeasure) =
      (∫ t, R.heatB M t * (t⁻¹ * heatQprimed ev coef r h t) ∂heatMeasure) -
        (h : ℝ) * ∫ t in Ioc 0 1, R.heatB M t / t := by
    calc (∫ t, R.heatB M t * (t⁻¹ * heatK ev t) ∂heatMeasure)
        = ∫ t, ((R.heatB M t * (t⁻¹ * heatQprimed ev coef r h t) +
            ∑ m ∈ Finset.range (r + 1), coef m * (t ^ (-1 - ((m : ℝ) + 1 / 2)) *
              R.heatB M t)) -
            (Ioc (0 : ℝ) 1).indicator (fun t => (h : ℝ) * (R.heatB M t / t)) t)
              ∂heatMeasure := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact hpt t ht
      _ = ((∫ t, R.heatB M t * (t⁻¹ * heatQprimed ev coef r h t) ∂heatMeasure) +
            ∑ m ∈ Finset.range (r + 1), ∫ t, coef m * (t ^ (-1 - ((m : ℝ) + 1 / 2)) *
              R.heatB M t) ∂heatMeasure) -
            ∫ t, (Ioc (0 : ℝ) 1).indicator (fun t => (h : ℝ) * (R.heatB M t / t)) t
              ∂heatMeasure := by
          rw [integral_sub h1 hind,
            integral_add hQint (integrable_finset_sum _ hmoments),
            integral_finset_sum _ hmoments]
      _ = (∫ t, R.heatB M t * (t⁻¹ * heatQprimed ev coef r h t) ∂heatMeasure) -
            (h : ℝ) * ∫ t in Ioc 0 1, R.heatB M t / t := by
          rw [Finset.sum_eq_zero fun m hm => by
            rw [integral_const_mul, (R.integral_heatB_rpow M hM m (hmom_m m hm)
              (hmomO' m hm)).2, mul_zero], add_zero, integral_indicator_Ioc_heat,
            integral_const_mul]
  have hmk : (fun t => R.modKernel M t * heatK ev t) =
      fun t => -(R.heatB M t * (t⁻¹ * heatK ev t)) := by
    funext t
    unfold Regulator.modKernel
    ring
  rw [hmk, integral_neg, hval] at hL
  convert hL using 1
  ring

/-- **Proposition 5.2, equation (5.9), logarithmic form.**
`log|Z'_M| - h log M → -(1/2) ∫ Q̃(t) dt/t + (h/2) β`. -/
theorem Regulator.tendsto_logModulus_primed (R : Regulator) (P : ℕ) (hP : 0 < P)
    (hmomE : ∀ q, 0 < q → q < P → ∑ j, R.weight j * R.scale j ^ (2 * q) = 0)
    (r : ℕ) (hrP : r < P) (hmomO : ∀ m ≤ r, ∑ j, R.weight j * R.scale j ^ (2 * m + 1) = 0)
    (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0) (s : ℝ) (hs : 0 < s) (hsP : s < 2 * (P : ℝ))
    (hW : Summable fun k => (|ev k| ^ s)⁻¹) (coef : ℕ → ℝ) (h : ℕ)
    (hQ : Integrable (fun t => t⁻¹ * heatQprimed ev coef r h t) heatMeasure) :
    Tendsto (fun M : ℝ => (∑' k, R.logModulus M (ev k)) - h * Real.log M) atTop
      (𝓝 (-(1 / 2) * (∫ t, t⁻¹ * heatQprimed ev coef r h t ∂heatMeasure) +
        (h / 2) * R.betaConst)) := by
  have hlim : Tendsto (fun M : ℝ =>
      ∫ t, R.heatB M t * (t⁻¹ * heatQprimed ev coef r h t) ∂heatMeasure) atTop
      (𝓝 (∫ t, t⁻¹ * heatQprimed ev coef r h t ∂heatMeasure)) :=
    tendsto_integral_filter_of_dominated_convergence
      (fun t => (1 + ∑ j, |R.weight j|) * |t⁻¹ * heatQprimed ev coef r h t|)
      (Eventually.of_forall fun M =>
        (R.measurable_heatB M).aestronglyMeasurable.mul hQ.aestronglyMeasurable)
      (Eventually.of_forall fun M => by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (R.abs_heatB_le M t (le_of_lt ht)) (abs_nonneg _))
      (hQ.abs.const_mul _)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        simpa only [one_mul] using
          (R.tendsto_heatB t ht).mul_const (t⁻¹ * heatQprimed ev coef r h t))
  have h2 := (hlim.const_mul (-(1 / 2))).add (R.tendsto_integral_heatB_div.const_mul ((h : ℝ) / 2))
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  rw [(R.hasSum_logModulus_primed P hP hmomE r hrP hmomO ev h0 s hs hsP hW coef h hQ M
    hM).tsum_eq]
  ring

/-- **Proposition 5.2, equation (5.9).** For the binomial regulator of order `2n`, with the
inputs of Theorem 3.1 for the nonzero eigenvalues and `Q̃(t)/t` integrable,
`M^{-h} |Z'_M| → C_N(D) = exp(-(1/2) ∫ Q̃(t) dt/t + (h/2) β_N)`, equation (5.12). -/
theorem binomialRegulator_tendsto_primed (n r : ℕ) (hrn : r < n)
    (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0) (s : ℝ) (hs : 0 < s) (hsn : s < 2 * (n : ℝ))
    (hW : Summable fun k => (|ev k| ^ s)⁻¹) (C α : ℝ) (hα : -(1 / 2) < α)
    (hBF : ∀ t, 0 < t → t ≤ 1 → |heatTrace ev t| ≤ C * t ^ α) (coef : ℕ → ℝ) (h : ℕ)
    (hQ : Integrable (fun t => t⁻¹ * heatQprimed ev coef r h t) heatMeasure) :
    Tendsto (fun M : ℝ => (M ^ h)⁻¹ * ‖∏' k, groupedFactor (binomialRegulator (2 * n)
        (by omega)) (fun j => coefficient (2 * n) (j.val + 1)) M (ev k)‖) atTop
      (𝓝 (Real.exp (-(1 / 2) * (∫ t, t⁻¹ * heatQprimed ev coef r h t ∂heatMeasure) +
        (h / 2) * (binomialRegulator (2 * n) (by omega)).betaConst))) := by
  have hsp := binomialRegulator_spectralHypotheses_of_weyl_bf n (by omega) ev h0 s hs
    (by linarith) hW C α hα hBF
  have hmomE : ∀ q, 0 < q → q < n → ∑ j, (binomialRegulator (2 * n) (by omega)).weight j *
      (binomialRegulator (2 * n) (by omega)).scale j ^ (2 * q) = 0 :=
    fun q hq0 hq => binomialRegulator_moment (2 * n) (by omega) (2 * q) (by omega) (by omega)
  have hmomO : ∀ m ≤ r, ∑ j, (binomialRegulator (2 * n) (by omega)).weight j *
      (binomialRegulator (2 * n) (by omega)).scale j ^ (2 * m + 1) = 0 :=
    fun m hm => binomialRegulator_moment (2 * n) (by omega) (2 * m + 1) (by omega) (by omega)
  have hlog := (binomialRegulator (2 * n) (by omega)).tendsto_logModulus_primed n (by omega)
    hmomE r hrn hmomO ev h0 s hs hsn hW coef h hQ
  refine (Real.continuous_exp.tendsto _).comp hlog |>.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  have hL := (binomialRegulator (2 * n) (by omega)).hasSum_logModulus ev h0
    (summable_exp_of_weyl ev h0 s hs hW) M
    ((binomialRegulator (2 * n) (by omega)).modulus_integrable_of_weyl n (by omega) hmomE ev
      h0 s hs hsn hW M)
  have hp := (binomialRegulator (2 * n) (by omega)).hasProd_groupedFactor
    (fun j => coefficient (2 * n) (j.val + 1)) (fun j => rfl) ev hsp M hM _ hL.summable.hasSum
  rw [hp.tprod_eq, Complex.norm_exp, Function.comp_apply, Real.exp_sub, Real.exp_nat_mul,
    Real.exp_log hM]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
  rw [div_eq_inv_mul]

/-! ## The primed Pfaffian -/

lemma heatQprimed_pair (ev : ℕ → ℝ)
    (hsumK : ∀ t, 0 < t → Summable fun k => Real.exp (-t * ev k ^ 2))
    (coef : ℕ → ℝ) (r d : ℕ) (t : ℝ) (ht : 0 < t) :
    heatQprimed (pairSpectrum ev) coef r (2 * d) t =
      2 * heatQprimed ev (fun m => coef m / 2) r d t := by
  unfold heatQprimed
  rw [heatK_pair ev hsumK t ht, heatS_half]
  by_cases hmem : t ∈ Ioc (0 : ℝ) 1
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
    push_cast
    ring
  · rw [Set.indicator_of_not_mem hmem, Set.indicator_of_not_mem hmem]
    ring

/-- **Proposition 5.2, Pfaffian part.** List each `J`-pair of nonzero eigenvalues once in `ev`,
so that the nonzero spectrum is `pairSpectrum ev`, and let the kernel have dimension
`h = 2d`. Under the inputs of Theorem 3.1 for the nonzero spectrum and `Q̃(t)/t`
integrable, the primed Pfaffian `P'_M = ∏_k g_M(λ_k)` has phase limit `exp(-iπη/4)`, and
`M^{-h/2} |P'_M| → C_N(D)^{1/2}`. -/
theorem binomialRegulator_pfaffian_primed (n r : ℕ) (hrn : r < n) (ev : ℕ → ℝ)
    (h0 : ∀ i, pairSpectrum ev i ≠ 0) (s : ℝ) (hs : 0 < s) (hsn : s < 2 * (n : ℝ))
    (hW : Summable fun i => (|pairSpectrum ev i| ^ s)⁻¹) (C α : ℝ) (hα : -(1 / 2) < α)
    (hBF : ∀ t, 0 < t → t ≤ 1 → |heatTrace (pairSpectrum ev) t| ≤ C * t ^ α)
    (coef : ℕ → ℝ) (d : ℕ)
    (hQ : Integrable (fun t => t⁻¹ * heatQprimed (pairSpectrum ev) coef r (2 * d) t)
      heatMeasure) :
    Tendsto (fun M : ℝ => ∏' k, normalize (groupedFactor (binomialRegulator (2 * n)
        (by omega)) (fun j => coefficient (2 * n) (j.val + 1)) M (ev k))) atTop
      (𝓝 (unitPhase (-(Real.pi / 4) * etaHeat (pairSpectrum ev)))) ∧
    Tendsto (fun M : ℝ => (M ^ d)⁻¹ * ‖∏' k, groupedFactor (binomialRegulator (2 * n)
        (by omega)) (fun j => coefficient (2 * n) (j.val + 1)) M (ev k)‖) atTop
      (𝓝 (Real.sqrt (Real.exp
        (-(1 / 2) * (∫ t, t⁻¹ * heatQprimed (pairSpectrum ev) coef r (2 * d) t ∂heatMeasure) +
          ((2 * d : ℕ) / 2) * (binomialRegulator (2 * n) (by omega)).betaConst)))) := by
  have h0' : ∀ k, ev k ≠ 0 := fun k => by simpa only [pairSpectrum_two_mul] using h0 (2 * k)
  have hW' : Summable fun k => (|ev k| ^ s)⁻¹ := summable_of_pair (g := fun x => (|x| ^ s)⁻¹) hW
  have hsum := summable_abs_mode_of_weyl ev h0' s hs hW'
  have hsumK := summable_exp_of_weyl ev h0' s hs hW'
  have hBF' : ∀ t, 0 < t → t ≤ 1 → |heatTrace ev t| ≤ C / 2 * t ^ α := by
    intro t ht ht1
    have h := hBF t ht ht1
    rw [heatTrace_pair ev hsum t ht, abs_mul, abs_two] at h
    linarith
  constructor
  · have hT := binomialRegulator_tendsto_of_weyl_bf n (by omega) ev h0' s hs (by linarith) hW'
      (C / 2) α hα hBF'
    rw [etaHeat_pair ev hsum, show -(Real.pi / 4) * (2 * etaHeat ev) =
      -(Real.pi / 2) * etaHeat ev by ring]
    exact hT
  · have hQ' : Integrable (fun t => t⁻¹ * heatQprimed ev (fun m => coef m / 2) r d t)
        heatMeasure := by
      refine (hQ.const_mul (1 / 2)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [heatQprimed_pair ev hsumK coef r d t ht]
      ring
    have hT := binomialRegulator_tendsto_primed n r hrn ev h0' s hs hsn hW' (C / 2) α hα hBF'
      (fun m => coef m / 2) d hQ'
    have hint : (∫ t, t⁻¹ * heatQprimed ev (fun m => coef m / 2) r d t ∂heatMeasure) =
        (1 / 2) * ∫ t, t⁻¹ * heatQprimed (pairSpectrum ev) coef r (2 * d) t ∂heatMeasure := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [heatQprimed_pair ev hsumK coef r d t ht]
      ring
    rw [hint] at hT
    rw [← Real.exp_half]
    convert hT using 3
    push_cast
    ring

end PVEta
