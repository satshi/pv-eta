import PVEta.PaperChecks
import PVEta.EtaFunction

/-!
# Negative physical mass and zero modes (Theorem 5.1, phase part)

With masses `μ_j M`, `μ_j = 2j - 1`, and binomial weights `c_j`, `0 ≤ j ≤ N`, the
physical mass is `-M` and every regulator mass is positive. The PV factor of an
eigenvalue `x` is `∏_j (x + i μ_j M)^{c_j}`, equation (5.1).

Because `arctan` is odd, the phase of this factor is twice the phase of the
positive-scale regulator `negMassRegulator` with weights `-1/2, c_1/2, …, c_N/2`
and scales `1, 1, 3, …, 2N - 1`. Its weights sum to `-1`, so the theory of the
earlier files applies, and the phase lift tends to `-π η_heat` instead of
`-(π/2) η_heat`. A zero eigenvalue contributes the negative real factor (5.7).
Hence the phase tends to `exp(-iπ(η + h))`, equation (5.2), and the half lift
used for Pfaffians, with `h = 2d`, tends to `exp(-iπ(η + 2d)/2)`, equation (5.3).
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology BigOperators
namespace PVEta

/-- `μ_j = 2j - 1`. -/
def negMassScale (j : ℕ) : ℝ := 2 * (j : ℝ) - 1

/-- The negative-mass PV factor `∏_{j=0}^N (x + i μ_j M)^{c_j}`, equation (5.1). -/
def negMassFactor (N : ℕ) (M x : ℝ) : ℂ :=
  ∏ j ∈ Finset.range (N + 1),
    ((x : ℂ) + Complex.I * ((negMassScale j * M : ℝ) : ℂ)) ^ coefficient N j

/-- Weights of the auxiliary positive-scale regulator: `c_j sgn(μ_j) / 2`. -/
def negW (N j : ℕ) : ℝ := if j = 0 then -1 / 2 else (coefficient N j : ℝ) / 2

/-- Scales of the auxiliary positive-scale regulator: `|μ_j|`. -/
def negS (j : ℕ) : ℝ := if j = 0 then 1 else 2 * (j : ℝ) - 1

lemma negMassScale_zero : negMassScale 0 = -1 := by norm_num [negMassScale]

lemma negW_zero (N : ℕ) : negW N 0 = -1 / 2 := by simp [negW]

lemma negW_of_ne (N : ℕ) {j : ℕ} (hj : j ≠ 0) : negW N j = (coefficient N j : ℝ) / 2 := by
  simp [negW, hj]

lemma negS_zero : negS 0 = 1 := by simp [negS]

lemma negS_of_ne {j : ℕ} (hj : j ≠ 0) : negS j = negMassScale j := by
  simp [negS, negMassScale, hj]

lemma coefficient_zero_real (N : ℕ) : (coefficient N 0 : ℝ) = 1 := by simp [coefficient]

lemma negW_sum (N : ℕ) (hN : 0 < N) : ∑ j : Fin (N + 1), negW N j.val = -1 := by
  rw [Fin.sum_univ_succ]
  have h0 : negW N ((0 : Fin (N + 1)) : ℕ) = -1 / 2 := by simp [negW]
  have hs : ∀ i : Fin N, negW N ((Fin.succ i : Fin (N + 1)) : ℕ) =
      (coefficient N (i.val + 1) : ℝ) / 2 := by
    intro i
    simp [negW]
  rw [h0, Finset.sum_congr rfl fun i _ => hs i, ← Finset.sum_div, coefficient_tail_sum N hN]
  norm_num

/-- The positive-scale regulator whose phase is half that of the negative-mass factor. -/
def negMassRegulator (N : ℕ) (hN : 0 < N) : Regulator where
  count := N + 1
  weight j := negW N j.val
  scale j := negS j.val
  scale_pos j := by
    unfold negS
    split_ifs with h
    · norm_num
    · have : (1 : ℝ) ≤ j.val := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      linarith
  weight_sum := negW_sum N hN

lemma negMassRegulator_angle (N : ℕ) (hN : 0 < N) (M x : ℝ) :
    (negMassRegulator N hN).angle M x =
      ∑ j ∈ Finset.range (N + 1), negW N j * Real.arctan (negS j * M / x) :=
  Fin.sum_univ_eq_sum_range (fun j => negW N j * Real.arctan (negS j * M / x)) (N + 1)

lemma negMassRegulator_moment (N : ℕ) (hN : 0 < N) (n : ℕ) :
    ∑ j, (negMassRegulator N hN).weight j * (negMassRegulator N hN).scale j ^ n =
      ∑ j ∈ Finset.range (N + 1), negW N j * negS j ^ n :=
  Fin.sum_univ_eq_sum_range (fun j => negW N j * negS j ^ n) (N + 1)

lemma unitPhase_add (a b : ℝ) : unitPhase (a + b) = unitPhase a * unitPhase b := by
  simp only [unitPhase, Complex.ofReal_add, add_mul, Complex.exp_add]

lemma unitPhase_neg_pi : unitPhase (-Real.pi) = -1 := by
  unfold unitPhase
  rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

lemma normalize_neg_ofReal {P : ℝ} (hP : 0 < P) : normalize (-(P : ℂ)) = -1 := by
  have hne : (P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP.ne'
  have hn : ‖(P : ℂ)‖ = P := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP]
  unfold normalize
  rw [norm_neg, hn, neg_div, div_self hne]

/-! ## The phase of one factor -/

/-- Since `∑ c_j = 0`, the factor is `∏_j (1 + i μ_j M / x)^{c_j}`. -/
lemma negMassFactor_eq (N : ℕ) (hN : 0 < N) (M x : ℝ) (hx : x ≠ 0) :
    negMassFactor N M x = ∏ j ∈ Finset.range (N + 1),
      (1 + ((negMassScale j * M / x : ℝ) : ℂ) * Complex.I) ^ coefficient N j := by
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hfac : ∀ j : ℕ, (x : ℂ) + Complex.I * ((negMassScale j * M : ℝ) : ℂ) =
      (x : ℂ) * (1 + ((negMassScale j * M / x : ℝ) : ℂ) * Complex.I) := by
    intro j
    push_cast
    field_simp
    ring
  unfold negMassFactor
  simp_rw [hfac, mul_zpow]
  rw [Finset.prod_mul_distrib, prod_zpow_eq_zpow_sum₀ _ _ hxc, coefficient_sum N hN,
    zpow_zero, one_mul]

/-- `∑_j c_j arctan(μ_j M / x)` is twice the angle of `negMassRegulator`. -/
lemma negMass_angle (N : ℕ) (hN : 0 < N) (M x : ℝ) :
    ∑ j ∈ Finset.range (N + 1), (coefficient N j : ℝ) * Real.arctan (negMassScale j * M / x) =
      2 * (negMassRegulator N hN).angle M x := by
  rw [negMassRegulator_angle, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = 0
  · subst hj
    rw [coefficient_zero_real, negW_zero, negS_zero, negMassScale_zero,
      show (-1 : ℝ) * M / x = -(1 * M / x) by ring, Real.arctan_neg]
    ring
  · rw [negW_of_ne N hj, negS_of_ne hj]
    ring

/-- The normalized negative-mass factor is `exp(2iθ)`, with `θ` the angle of
`negMassRegulator`. -/
theorem normalize_negMassFactor (N : ℕ) (hN : 0 < N) (M x : ℝ) (hx : x ≠ 0) :
    normalize (negMassFactor N M x) = unitPhase (2 * (negMassRegulator N hN).angle M x) := by
  rw [← negMass_angle N hN M x, negMassFactor_eq N hN M x hx, normalize_prod, unitPhase_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [normalize_zpow, normalize_one_add_I, unitPhase_int_mul]

/-- A zero eigenvalue contributes the phase `-1`, equation (5.7). -/
theorem normalize_negMassFactor_zero (N : ℕ) (hN : 0 < N) (M : ℝ) (hM : M ≠ 0) :
    normalize (negMassFactor N M 0) = -1 := by
  have hz : negMassFactor N M 0 =
      -(((∏ j ∈ Finset.range N, (2 * (j : ℝ) + 1) ^ coefficient N (j + 1) : ℝ)) : ℂ) := by
    rw [← zeroMode_factor N hN M hM]
    unfold negMassFactor negMassScale
    simp only [Complex.ofReal_zero, zero_add]
  rw [hz]
  exact normalize_neg_ofReal (zeroMode_product_pos N)

/-! ## Moments of the auxiliary regulator -/

/-- `∑_{j=0}^N c_j (2j - 1)^k = 0` for `k < N`, since `2j - 1` is affine in `j`. -/
lemma shifted_moment (N k : ℕ) (hk : k < N) :
    ∑ j ∈ Finset.range (N + 1), (coefficient N j : ℝ) * (2 * (j : ℝ) - 1) ^ k = 0 := by
  have hz : ∀ m ∈ Finset.range (k + 1),
      ∑ j ∈ Finset.range (N + 1), (coefficient N j : ℝ) * (j : ℝ) ^ m = 0 := by
    intro m hm
    have h := altMoment_eq_zero N m (by have := Finset.mem_range.mp hm; omega)
    unfold altMoment at h
    have h' := congrArg (fun z : ℤ => (z : ℝ)) h
    push_cast at h'
    simp only [coefficient]
    push_cast
    exact h'
  simp_rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun m hm => ?_
  calc ∑ j ∈ Finset.range (N + 1),
        (coefficient N j : ℝ) * ((2 * (j : ℝ)) ^ m * (-1) ^ (k - m) * (k.choose m : ℝ))
      = (2 ^ m * (-1) ^ (k - m) * (k.choose m : ℝ)) *
          ∑ j ∈ Finset.range (N + 1), (coefficient N j : ℝ) * (j : ℝ) ^ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = 0 := by rw [hz m hm, mul_zero]

lemma negMassRegulator_odd_moment (r : ℕ) (hr : 0 < r) (q : ℕ) (hq : q < r) :
    ∑ j, (negMassRegulator (2 * r) (by omega)).weight j *
      (negMassRegulator (2 * r) (by omega)).scale j ^ (2 * q + 1) = 0 := by
  have hodd : ((-1 : ℝ)) ^ (2 * q + 1) = -1 := by
    rw [pow_succ, pow_mul]
    norm_num
  have hterm : ∀ j ∈ Finset.range (2 * r + 1), negW (2 * r) j * negS j ^ (2 * q + 1) =
      (coefficient (2 * r) j : ℝ) * (2 * (j : ℝ) - 1) ^ (2 * q + 1) / 2 := by
    intro j _
    by_cases hj : j = 0
    · subst hj
      rw [negW_zero, negS_zero, coefficient_zero_real, one_pow, Nat.cast_zero, mul_zero,
        zero_sub, hodd]
      ring
    · rw [negW_of_ne _ hj, negS_of_ne hj]
      unfold negMassScale
      ring
  rw [negMassRegulator_moment, Finset.sum_congr rfl hterm, ← Finset.sum_div,
    shifted_moment (2 * r) (2 * q + 1) (by omega), zero_div]

theorem negMassRegulator_spectralHypotheses_of_weyl_bf (r : ℕ) (hr : 0 < r)
    (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0)
    (s0 : ℝ) (hs0 : 0 < s0) (hsr : s0 < 2 * (r : ℝ) + 1)
    (hW : Summable fun k => (|ev k| ^ s0)⁻¹)
    (C α : ℝ) (hα : -(1 / 2) < α)
    (hBF : ∀ t, 0 < t → t ≤ 1 → |heatTrace ev t| ≤ C * t ^ α) :
    SpectralHypotheses ev (negMassRegulator (2 * r) (by omega)).kernel :=
  (negMassRegulator (2 * r) (by omega)).spectralHypotheses_of_weyl_bf r hr
    (fun q hq => negMassRegulator_odd_moment r hr q hq) ev h0 s0 hs0 hsr hW C α hα hBF

/-! ## The limits -/

theorem negMass_hasProd (N : ℕ) (hN : 0 < N) (ev : ℕ → ℝ)
    (hs : SpectralHypotheses ev (negMassRegulator N hN).kernel) (M : ℝ) (hM : 0 < M) :
    HasProd (fun k => normalize (negMassFactor N M (ev k)))
      (unitPhase (2 * (negMassRegulator N hN).phaseLift ev M)) := by
  have h : HasSum (fun k => 2 * (negMassRegulator N hN).angle M (ev k))
      (2 * (negMassRegulator N hN).phaseLift ev M) :=
    ((negMassRegulator N hN).hasSum_angle ev hs M hM).summable.hasSum.mul_left 2
  have hc : HasSum (fun k => ((2 * (negMassRegulator N hN).angle M (ev k) : ℝ) : ℂ) * Complex.I)
      (((2 * (negMassRegulator N hN).phaseLift ev M : ℝ) : ℂ) * Complex.I) :=
    (Complex.hasSum_ofReal.mpr h).mul_right Complex.I
  have hfun : (fun k => normalize (negMassFactor N M (ev k))) =
      fun k => unitPhase (2 * (negMassRegulator N hN).angle M (ev k)) := by
    funext k
    exact normalize_negMassFactor N hN M (ev k) (hs.nonzero k)
  rw [hfun]
  exact hc.cexp

/-- Nonzero modes: the normalized negative-mass product tends to `exp(-iπ η_heat)`. -/
theorem negMass_tendsto_nonzero (N : ℕ) (hN : 0 < N) (ev : ℕ → ℝ)
    (hs : SpectralHypotheses ev (negMassRegulator N hN).kernel) :
    Tendsto (fun M : ℝ => ∏' k, normalize (negMassFactor N M (ev k))) atTop
      (𝓝 (unitPhase (-Real.pi * etaHeat ev))) := by
  have hlim := ((negMassRegulator N hN).tendsto_phaseLift ev hs).const_mul 2
  have h2 : Tendsto (fun M => unitPhase (2 * (negMassRegulator N hN).phaseLift ev M)) atTop
      (𝓝 (unitPhase (2 * (-(Real.pi / 2) * etaHeat ev)))) :=
    continuous_unitPhase.continuousAt.tendsto.comp hlim
  rw [show 2 * (-(Real.pi / 2) * etaHeat ev) = -Real.pi * etaHeat ev by ring] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  exact (negMass_hasProd N hN ev hs M hM).tprod_eq.symm

/-- **Theorem 5.1, equation (5.2).** With `h` zero modes, the normalized negative-mass
product tends to `exp(-iπ(η_heat + h))`. -/
theorem negMass_tendsto (N : ℕ) (hN : 0 < N) (ev : ℕ → ℝ)
    (hs : SpectralHypotheses ev (negMassRegulator N hN).kernel) (h : ℕ) :
    Tendsto (fun M : ℝ => normalize (negMassFactor N M 0) ^ h *
        ∏' k, normalize (negMassFactor N M (ev k))) atTop
      (𝓝 (unitPhase (-Real.pi * (etaHeat ev + h)))) := by
  have harg : -Real.pi * (etaHeat ev + h) =
      ((h : ℤ) : ℝ) * (-Real.pi) + -Real.pi * etaHeat ev := by
    push_cast
    ring
  have hval : unitPhase (-Real.pi * (etaHeat ev + h)) =
      (-1) ^ h * unitPhase (-Real.pi * etaHeat ev) := by
    rw [harg, unitPhase_add, unitPhase_int_mul, unitPhase_neg_pi, zpow_natCast]
  have hlim := (tendsto_const_nhds : Tendsto (fun _ : ℝ => ((-1 : ℂ)) ^ h) atTop
    (𝓝 ((-1) ^ h))).mul (negMass_tendsto_nonzero N hN ev hs)
  rw [hval]
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  rw [normalize_negMassFactor_zero N hN M hM.ne']

/-- **Theorem 5.1, equation (5.3).** The half lift used for Pfaffians, with `h = 2d`
zero modes contributing `d` factors, tends to `exp(-iπ(η_heat + 2d)/2)`. -/
theorem negMass_tendsto_halfPhase (N : ℕ) (hN : 0 < N) (ev : ℕ → ℝ)
    (hs : SpectralHypotheses ev (negMassRegulator N hN).kernel) (d : ℕ) :
    Tendsto (fun M : ℝ => normalize (negMassFactor N M 0) ^ d *
        unitPhase ((negMassRegulator N hN).phaseLift ev M)) atTop
      (𝓝 (unitPhase (-(Real.pi / 2) * (etaHeat ev + 2 * d)))) := by
  have harg : -(Real.pi / 2) * (etaHeat ev + 2 * d) =
      ((d : ℤ) : ℝ) * (-Real.pi) + -(Real.pi / 2) * etaHeat ev := by
    push_cast
    ring
  have hval : unitPhase (-(Real.pi / 2) * (etaHeat ev + 2 * d)) =
      (-1) ^ d * unitPhase (-(Real.pi / 2) * etaHeat ev) := by
    rw [harg, unitPhase_add, unitPhase_int_mul, unitPhase_neg_pi, zpow_natCast]
  have hphase : Tendsto (fun M => unitPhase ((negMassRegulator N hN).phaseLift ev M)) atTop
      (𝓝 (unitPhase (-(Real.pi / 2) * etaHeat ev))) :=
    continuous_unitPhase.continuousAt.tendsto.comp
      ((negMassRegulator N hN).tendsto_phaseLift ev hs)
  have hlim := (tendsto_const_nhds : Tendsto (fun _ : ℝ => ((-1 : ℂ)) ^ d) atTop
    (𝓝 ((-1) ^ d))).mul hphase
  rw [hval]
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  rw [normalize_negMassFactor_zero N hN M hM.ne']

/-- **Theorem 5.1 with its analytic input and `η_D(0)`.** For even `N = 2r`, if
`∑|λ_k|^{-s₀} < ∞` with `0 < s₀ < 2r + 1` and `|T(t)| ≤ C t^α` on `(0, 1]` with
`α > -1/2`, then for every holomorphic continuation `G` of the eta series to
`Re s > -1 - 2α` the value `G 0` is real, and with `h` zero modes the normalized
negative-mass product tends to `exp(-iπ(G(0) + h))`. -/
theorem negMass_tendsto_spectralEta (r : ℕ) (hr : 0 < r)
    (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0)
    (s0 : ℝ) (hs0 : 0 < s0) (hsr : s0 < 2 * (r : ℝ) + 1)
    (hW : Summable fun k => (|ev k| ^ s0)⁻¹)
    (C α : ℝ) (hα : -(1 / 2) < α)
    (hBF : ∀ t, 0 < t → t ≤ 1 → |heatTrace ev t| ≤ C * t ^ α)
    (G : ℂ → ℂ) (hG : DifferentiableOn ℂ G {s : ℂ | -1 - 2 * α < s.re})
    (hGs : ∀ s : ℂ, s0 < s.re → G s = etaSeries ev s) (h : ℕ) :
    ∃ η : ℝ, G 0 = η ∧
      Tendsto (fun M : ℝ => normalize (negMassFactor (2 * r) M 0) ^ h *
          ∏' k, normalize (negMassFactor (2 * r) M (ev k))) atTop
        (𝓝 (unitPhase (-Real.pi * (η + h)))) :=
  ⟨etaHeat ev, eq_etaHeat_of_continuation ev h0 s0 hs0 hW C α hα hBF G hG hGs,
    negMass_tendsto (2 * r) (by omega) ev
      (negMassRegulator_spectralHypotheses_of_weyl_bf r hr ev h0 s0 hs0 hsr hW C α hα hBF) h⟩

end PVEta
