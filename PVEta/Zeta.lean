import PVEta.Primed

/-!
# The zeta determinant (Proposition 3.4)

Let `ζ(s) = ∑_k (λ_k²)^{-s}`, convergent for `Re s > s₀/2` when `∑|λ_k|^{-s₀} < ∞`, and let
`K(t) = ∑_k e^{-tλ_k²} = ∑_{m ≤ r} a_m t^{-(m+1/2)} + Q(t)` with `|Q(t)| ≤ C t^β` on `(0, 1]`,
`β > 0`. Splitting the Mellin transform of `K` at `t = 1` gives, for `Re s` large,
`Γ(s) ζ(s) = ∫_0^1 t^{s-1} Q dt + ∑_m a_m/(s - m - 1/2) + ∫_1^∞ t^{s-1} K dt`,
equation (3.34). The right-hand side is holomorphic on `Re s > -β` away from the points
`m + 1/2`; the last integral is entire because `K` decays exponentially. Hence
`ζ = Γ⁻¹ × (…)` continues to the half-plane `Re s > -β`, slit along `[1/2, ∞)`, and since
`1/Γ(s) = s + O(s²)`, `ζ'(0)` is the bracket at `s = 0`, which is `∫_0^∞ Q(t) dt/t`.
Therefore `𝒩(D) = exp(-ζ'(0)/2) = (det_ζ D²)^{1/2}`, equation (3.33).
-/
noncomputable section
open MeasureTheory Filter Set Asymptotics
open scoped Topology BigOperators
namespace PVEta

/-- The zeta function of `D²`, `ζ(s) = ∑_k (λ_k²)^{-s}`. -/
def zetaSeries (ev : ℕ → ℝ) (s : ℂ) : ℂ := ∑' k, (((ev k ^ 2 : ℝ)) : ℂ) ^ (-s)

/-- `Q(t) = K(t) - ∑_{m ≤ r} a_m t^{-(m+1/2)}`, equation (3.2). -/
def heatQ (ev : ℕ → ℝ) (coef : ℕ → ℝ) (r : ℕ) (t : ℝ) : ℝ := heatK ev t - heatS coef r t

/-- The half-plane `Re s > -β`, slit along `[1/2, ∞)`, which avoids the poles `m + 1/2`. -/
def zetaDomain (β : ℝ) : Set ℂ := {s | -β < s.re ∧ (s.im ≠ 0 ∨ s.re < 1 / 2)}

/-- `∫_0^1 t^{s-1} Q(t) dt`. -/
def zetaPart0 (ev : ℕ → ℝ) (coef : ℕ → ℝ) (r : ℕ) (s : ℂ) : ℂ :=
  mellin (fun t => (((Ioc (0 : ℝ) 1).indicator (heatQ ev coef r) t : ℝ) : ℂ)) s

/-- `∑_{m ≤ r} a_m / (s - (m + 1/2))`. -/
def zetaPoles (coef : ℕ → ℝ) (r : ℕ) (s : ℂ) : ℂ :=
  ∑ m ∈ Finset.range (r + 1), (coef m : ℂ) / (s - ((m : ℂ) + 1 / 2))

/-- `∫_1^∞ t^{s-1} K(t) dt`. -/
def zetaPart1 (ev : ℕ → ℝ) (s : ℂ) : ℂ :=
  mellin (fun t => (((Ioi (1 : ℝ)).indicator (heatK ev) t : ℝ) : ℂ)) s

/-- The continuation `Γ(s)⁻¹ (∫_0^1 t^{s-1} Q + ∑_m a_m/(s - m - 1/2) + ∫_1^∞ t^{s-1} K)`. -/
def zetaCont (ev : ℕ → ℝ) (coef : ℕ → ℝ) (r : ℕ) (s : ℂ) : ℂ :=
  (Complex.Gamma s)⁻¹ * (zetaPart0 ev coef r s + zetaPoles coef r s + zetaPart1 ev s)

/-! ## The domain -/

lemma isOpen_zetaDomain (β : ℝ) : IsOpen (zetaDomain β) := by
  have h1 : IsOpen {s : ℂ | -β < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {s : ℂ | s.im ≠ 0} := isOpen_ne_fun Complex.continuous_im continuous_const
  have h3 : IsOpen {s : ℂ | s.re < 1 / 2} := isOpen_lt Complex.continuous_re continuous_const
  exact h1.inter (h2.union h3)

lemma zero_mem_zetaDomain (β : ℝ) (hβ : 0 < β) : (0 : ℂ) ∈ zetaDomain β := by
  refine ⟨?_, Or.inr ?_⟩ <;> simp only [Complex.zero_re] <;> linarith

lemma isPreconnected_zetaDomain (β : ℝ) (hβ : 0 < β) : IsPreconnected (zetaDomain β) := by
  refine isPreconnected_of_forall 0 fun y hy => ⟨segment ℝ 0 y, ?_, left_mem_segment ℝ 0 y,
    right_mem_segment ℝ 0 y, (convex_segment 0 y).isPreconnected⟩
  rintro z ⟨a, b, ha, hb, hab, rfl⟩
  obtain ⟨hy1, hy2⟩ := hy
  have hb1 : b ≤ 1 := by linarith
  simp only [zetaDomain, Set.mem_setOf_eq, smul_zero, zero_add, Complex.smul_re,
    Complex.smul_im, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · rcases le_or_lt 0 y.re with h | h
    · nlinarith
    · nlinarith
  · rcases hy2 with h | h
    · rcases eq_or_lt_of_le hb with hb0 | hb0
      · right
        rw [← hb0, zero_mul]
        norm_num
      · left
        exact mul_ne_zero hb0.ne' h
    · right
      rcases le_or_lt 0 y.re with h' | h'
      · nlinarith
      · nlinarith

lemma ne_pole_of_mem_zetaDomain (β : ℝ) (s : ℂ) (hs : s ∈ zetaDomain β) (m : ℕ) :
    s - ((m : ℂ) + 1 / 2) ≠ 0 := by
  intro h
  have hs' : s = (m : ℂ) + 1 / 2 := sub_eq_zero.mp h
  rcases hs.2 with h1 | h1
  · apply h1
    rw [hs']
    simp
  · have : s.re = (m : ℝ) + 1 / 2 := by rw [hs']; simp
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith

/-! ## Spectral bounds -/

/-- The nonzero eigenvalues are bounded away from zero. -/
lemma exists_sq_lower_bound (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0) (s0 : ℝ) (hs0 : 0 < s0)
    (hW : Summable fun k => (|ev k| ^ s0)⁻¹) : ∃ m : ℝ, 0 < m ∧ ∀ k, m ≤ ev k ^ 2 := by
  obtain ⟨K, hK⟩ :=
    Filter.eventually_atTop.mp (hW.tendsto_atTop_zero.eventually (gt_mem_nhds one_pos))
  have hne : (insert (1 : ℝ) ((Finset.range K).image fun k => ev k ^ 2)).Nonempty :=
    Finset.insert_nonempty _ _
  refine ⟨_, (Finset.lt_min'_iff _ hne).mpr fun y hy => ?_, fun k => ?_⟩
  · rw [Finset.mem_insert, Finset.mem_image] at hy
    rcases hy with h | ⟨k, _, hk⟩
    · rw [h]
      exact one_pos
    · rw [← hk]
      exact sq_pos_of_ne_zero (h0 k)
  · by_cases hk : k < K
    · exact Finset.min'_le _ _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk)))
    · have h1 := hK k (by omega)
      have hpos : 0 < |ev k| := abs_pos.mpr (h0 k)
      have hgt : 1 < |ev k| := by
        rcases lt_or_le 1 |ev k| with hlt | hle
        · exact hlt
        · rw [← Real.rpow_neg hpos.le] at h1
          have := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hpos hle (by linarith : -s0 ≤ 0)
          linarith
      have h2 : 1 < ev k ^ 2 := by nlinarith [sq_abs (ev k)]
      exact (Finset.min'_le _ 1 (Finset.mem_insert_self _ _)).trans h2.le

/-- `K(t) ≤ e^{m} K(1) e^{-mt}` for `t ≥ 1`, if every `λ_k² ≥ m`. -/
lemma heatK_le_exp (ev : ℕ → ℝ)
    (hsumK : ∀ t, 0 < t → Summable fun k => Real.exp (-t * ev k ^ 2))
    (m : ℝ) (hm : ∀ k, m ≤ ev k ^ 2) (t : ℝ) (ht : 1 ≤ t) :
    heatK ev t ≤ Real.exp m * heatK ev 1 * Real.exp (-m * t) := by
  have he : Real.exp m * heatK ev 1 * Real.exp (-m * t) =
      ∑' k, Real.exp (-(t - 1) * m) * Real.exp (-1 * ev k ^ 2) := by
    rw [tsum_mul_left]
    unfold heatK
    rw [show Real.exp (-(t - 1) * m) = Real.exp m * Real.exp (-m * t) by
      rw [← Real.exp_add]
      congr 1
      ring]
    ring
  rw [he]
  refine Summable.tsum_le_tsum (fun k => ?_) (hsumK t (by linarith))
    ((hsumK 1 one_pos).mul_left _)
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [hm k])

lemma measurable_heatS (coef : ℕ → ℝ) (r : ℕ) : Measurable (heatS coef r) := by
  show Measurable fun t => ∑ m ∈ Finset.range (r + 1), coef m * t ^ (-((m : ℝ) + 1 / 2))
  exact Finset.measurable_sum _ fun m _ => (measurable_id.pow_const _).const_mul _

/-! ## The three pieces are holomorphic -/

section Pieces

variable (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0) (s0 : ℝ) (hs0 : 0 < s0)
  (hW : Summable fun k => (|ev k| ^ s0)⁻¹) (coef : ℕ → ℝ) (r : ℕ) (C β : ℝ) (hβ : 0 < β)
  (hQ : ∀ t, 0 < t → t ≤ 1 → |heatQ ev coef r t| ≤ C * t ^ β)
include h0 hs0 hW

lemma aestronglyMeasurable_heatQ :
    AEStronglyMeasurable (heatQ ev coef r) heatMeasure :=
  (aestronglyMeasurable_heatK ev (summable_exp_of_weyl ev h0 s0 hs0 hW)).sub
    (measurable_heatS coef r).aestronglyMeasurable

include hβ hQ in
lemma integrableOn_indicator_heatQ :
    IntegrableOn ((Ioc (0 : ℝ) 1).indicator (heatQ ev coef r)) (Ioi 0) := by
  refine integrableOn_Ioi_of_rpow_bounds _ 1 one_pos
    ((aestronglyMeasurable_heatQ ev h0 s0 hs0 hW coef r).indicator measurableSet_Ioc)
    C β (by linarith) (fun t ht ht1 => ?_) 0 (-2) (by norm_num) (fun t ht => ?_)
  · rw [Set.indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht, ht1⟩)]
    exact hQ t ht ht1
  · rw [Set.indicator_of_not_mem (fun h => absurd h.2 (not_le.mpr ht)), abs_zero, zero_mul]

lemma integrableOn_heatK_Ioi_one (m : ℝ) (hm0 : 0 < m) (hm : ∀ k, m ≤ ev k ^ 2) :
    IntegrableOn (heatK ev) (Ioi 1) := by
  have hsumK := summable_exp_of_weyl ev h0 s0 hs0 hW
  have hg : IntegrableOn (fun t => Real.exp m * heatK ev 1 * Real.exp (-m * t)) (Ioi 1) :=
    Integrable.const_mul (integrableOn_exp_mul_Ioi (neg_neg_of_pos hm0) 1) _
  refine Integrable.mono' hg ((aestronglyMeasurable_heatK ev hsumK).mono_set
    (Set.Ioi_subset_Ioi zero_le_one)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (heatK_nonneg ev t)]
  exact heatK_le_exp ev hsumK m hm t (le_of_lt ht)

lemma integrableOn_indicator_heatK (m : ℝ) (hm0 : 0 < m) (hm : ∀ k, m ≤ ev k ^ 2) :
    IntegrableOn ((Ioi (1 : ℝ)).indicator (heatK ev)) (Ioi 0) :=
  ((integrableOn_heatK_Ioi_one ev h0 s0 hs0 hW m hm0 hm).integrable_indicator
    measurableSet_Ioi).integrableOn

omit h0 hs0 hW in
lemma isBigO_part0_top :
    (fun t => (((Ioc (0 : ℝ) 1).indicator (heatQ ev coef r) t : ℝ) : ℂ)) =O[atTop]
      fun t => Real.exp (-1 * t) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  rw [Set.indicator_of_not_mem (fun h => absurd h.2 (not_le.mpr ht))]
  simp only [Complex.ofReal_zero, norm_zero, one_mul]
  exact norm_nonneg _

omit h0 hs0 hW in
include hQ in
lemma isBigO_part0_bot :
    (fun t => (((Ioc (0 : ℝ) 1).indicator (heatQ ev coef r) t : ℝ) : ℂ)) =O[𝓝[>] 0]
      fun t : ℝ => t ^ (-(-β)) := by
  refine IsBigO.of_bound C ?_
  filter_upwards [inter_mem_nhdsWithin (Ioi (0 : ℝ)) (Iio_mem_nhds one_pos)] with t ht
  rw [Set.indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht.1, le_of_lt ht.2⟩), neg_neg, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht.1.le _)]
  exact hQ t ht.1 (le_of_lt ht.2)

lemma isBigO_part1_top (m : ℝ) (hm : ∀ k, m ≤ ev k ^ 2) :
    (fun t => (((Ioi (1 : ℝ)).indicator (heatK ev) t : ℝ) : ℂ)) =O[atTop]
      fun t => Real.exp (-m * t) := by
  have hsumK := summable_exp_of_weyl ev h0 s0 hs0 hW
  refine IsBigO.of_bound (Real.exp m * heatK ev 1) ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  rw [Set.indicator_of_mem (show t ∈ Ioi (1 : ℝ) from ht), Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (heatK_nonneg ev t), abs_of_pos (Real.exp_pos _)]
  exact heatK_le_exp ev hsumK m hm t (le_of_lt ht)

omit h0 hs0 hW in
lemma isBigO_part1_bot (b : ℝ) :
    (fun t => (((Ioi (1 : ℝ)).indicator (heatK ev) t : ℝ) : ℂ)) =O[𝓝[>] 0]
      fun t : ℝ => t ^ (-b) := by
  refine IsBigO.of_bound 0 ?_
  filter_upwards [inter_mem_nhdsWithin (Ioi (0 : ℝ)) (Iio_mem_nhds one_pos)] with t ht
  rw [Set.indicator_of_not_mem (fun h : t ∈ Ioi 1 => absurd ht.2 (not_lt.mpr (le_of_lt h)))]
  simp

include hβ hQ in
lemma differentiableAt_zetaPart0 (s : ℂ) (hs : -β < s.re) :
    DifferentiableAt ℂ (zetaPart0 ev coef r) s :=
  mellin_differentiableAt_of_isBigO_rpow_exp one_pos
    (IntegrableOn.locallyIntegrableOn (Integrable.ofReal
      (integrableOn_indicator_heatQ ev h0 s0 hs0 hW coef r C β hβ hQ)))
    (isBigO_part0_top ev coef r)
    (isBigO_part0_bot ev coef r C β hQ) hs

lemma differentiableAt_zetaPart1 (s : ℂ) : DifferentiableAt ℂ (zetaPart1 ev) s := by
  obtain ⟨m, hm0, hm⟩ := exists_sq_lower_bound ev h0 s0 hs0 hW
  exact mellin_differentiableAt_of_isBigO_rpow_exp hm0
    (IntegrableOn.locallyIntegrableOn (Integrable.ofReal
      (integrableOn_indicator_heatK ev h0 s0 hs0 hW m hm0 hm)))
    (isBigO_part1_top ev h0 s0 hs0 hW m hm) (isBigO_part1_bot ev (s.re - 1))
    (by linarith)

end Pieces

lemma differentiableAt_zetaPoles (coef : ℕ → ℝ) (r : ℕ) (β : ℝ) (s : ℂ)
    (hs : s ∈ zetaDomain β) : DifferentiableAt ℂ (zetaPoles coef r) s := by
  unfold zetaPoles
  exact DifferentiableAt.sum fun m _ => (differentiableAt_const _).div
    (differentiableAt_id.sub_const _) (ne_pole_of_mem_zetaDomain β s hs m)

theorem differentiableOn_zetaCont (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0) (s0 : ℝ) (hs0 : 0 < s0)
    (hW : Summable fun k => (|ev k| ^ s0)⁻¹) (coef : ℕ → ℝ) (r : ℕ) (C β : ℝ) (hβ : 0 < β)
    (hQ : ∀ t, 0 < t → t ≤ 1 → |heatQ ev coef r t| ≤ C * t ^ β) :
    DifferentiableOn ℂ (zetaCont ev coef r) (zetaDomain β) := fun s hs =>
  ((Complex.differentiable_one_div_Gamma s).mul
    (((differentiableAt_zetaPart0 ev h0 s0 hs0 hW coef r C β hβ hQ s hs.1).add
      (differentiableAt_zetaPoles coef r β s hs)).add
      (differentiableAt_zetaPart1 ev h0 s0 hs0 hW s))).differentiableWithinAt

/-! ## The Mellin transform of `K` -/

lemma integral_cpow_mul_exp_sq (x : ℝ) (hx : x ≠ 0) (w : ℂ) (hw : 0 < w.re) :
    ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (w - 1) * ((Real.exp (-t * x ^ 2) : ℝ) : ℂ) =
      Complex.Gamma w * (((x ^ 2 : ℝ)) : ℂ) ^ (-w) := by
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hpt : ∀ t : ℝ, (t : ℂ) ^ (w - 1) * ((Real.exp (-t * x ^ 2) : ℝ) : ℂ) =
      (t : ℂ) ^ (w - 1) * Complex.exp (-(((x ^ 2 : ℝ) : ℂ) * t)) := by
    intro t
    rw [Complex.ofReal_exp]
    congr 2
    push_cast
    ring
  simp_rw [hpt]
  rw [Complex.integral_cpow_mul_exp_neg_mul_Ioi hw hx2]
  simp only [one_div, Complex.ofReal_inv]
  rw [Complex.inv_cpow (((x ^ 2 : ℝ)) : ℂ) w
      (by rw [Complex.arg_ofReal_of_nonneg hx2.le]; exact Real.pi_pos.ne),
    ← Complex.cpow_neg]
  ring

lemma integral_norm_cpow_mul_exp_sq (x : ℝ) (hx : x ≠ 0) (w : ℂ) (hw : 0 < w.re) :
    ∫ t : ℝ in Ioi 0, ‖(t : ℂ) ^ (w - 1) * ((Real.exp (-t * x ^ 2) : ℝ) : ℂ)‖ =
      Real.Gamma w.re * (1 / x ^ 2) ^ w.re := by
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hcongr : (fun t : ℝ => ‖(t : ℂ) ^ (w - 1) * ((Real.exp (-t * x ^ 2) : ℝ) : ℂ)‖)
      =ᵐ[volume.restrict (Ioi 0)] fun t => t ^ (w.re - 1) * Real.exp (-(x ^ 2 * t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Complex.sub_re, Complex.one_re,
      show -t * x ^ 2 = -(x ^ 2 * t) by ring]
  rw [integral_congr_ae hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi hw hx2]
  ring

lemma one_div_sq_rpow (x σ : ℝ) : (1 / x ^ 2) ^ σ = (|x| ^ (2 * σ))⁻¹ := by
  rw [one_div, Real.inv_rpow (sq_nonneg _), ← sq_abs x, ← Real.rpow_natCast,
    ← Real.rpow_mul (abs_nonneg x)]
  norm_num

/-- `∫_0^∞ t^{s-1} K(t) dt = Γ(s) ζ(s)` for `Re s > s₀/2`. -/
theorem mellin_heatK (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0) (s0 : ℝ) (hs0 : 0 < s0)
    (hW : Summable fun k => (|ev k| ^ s0)⁻¹) (s : ℂ) (hs : s0 / 2 < s.re) :
    mellin (fun t => (heatK ev t : ℂ)) s = Complex.Gamma s * zetaSeries ev s := by
  have hw0 : 0 < s.re := by linarith
  have hσ := summable_rpow_inv_of_le ev h0 s0 (2 * s.re) hs0 (by linarith) hW
  have hFint : ∀ k, Integrable
      (fun t : ℝ => (t : ℂ) ^ (s - 1) * ((Real.exp (-t * ev k ^ 2) : ℝ) : ℂ))
      (volume.restrict (Ioi 0)) := by
    intro k
    refine Integrable.of_integral_ne_zero ?_
    rw [integral_cpow_mul_exp_sq (ev k) (h0 k) s hw0]
    refine mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos hw0) ?_
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (h0 k)))]
    exact Complex.exp_ne_zero _
  have hFsum : Summable fun k => ∫ t : ℝ in Ioi 0,
      ‖(t : ℂ) ^ (s - 1) * ((Real.exp (-t * ev k ^ 2) : ℝ) : ℂ)‖ :=
    (hσ.mul_left (Real.Gamma s.re)).congr fun k => by
      rw [integral_norm_cpow_mul_exp_sq (ev k) (h0 k) s hw0, one_div_sq_rpow]
  have hswap := integral_tsum_of_summable_integral_norm hFint hFsum
  rw [mellin]
  have hpt : (fun t : ℝ => (t : ℂ) ^ (s - 1) • ((heatK ev t : ℝ) : ℂ)) =
      fun t : ℝ => ∑' k, (t : ℂ) ^ (s - 1) * ((Real.exp (-t * ev k ^ 2) : ℝ) : ℂ) := by
    funext t
    simp only [heatK, smul_eq_mul, Complex.ofReal_tsum, tsum_mul_left]
  rw [hpt, ← hswap, tsum_congr fun k => integral_cpow_mul_exp_sq (ev k) (h0 k) s hw0,
    tsum_mul_left]
  rfl

/-! ## Agreement with the series for large `Re s` -/

lemma ofReal_rpow_heat (t : ℝ) (ht : 0 < t) (m : ℕ) :
    ((t ^ (-((m : ℝ) + 1 / 2)) : ℝ) : ℂ) = (t : ℂ) ^ (-((m : ℂ) + 1 / 2)) := by
  have h := Complex.ofReal_cpow ht.le (-((m : ℝ) + 1 / 2))
  push_cast at h
  exact h

theorem zetaCont_eq_zetaSeries (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0) (s0 : ℝ) (hs0 : 0 < s0)
    (hW : Summable fun k => (|ev k| ^ s0)⁻¹) (coef : ℕ → ℝ) (r : ℕ) (C β : ℝ) (hβ : 0 < β)
    (hQ : ∀ t, 0 < t → t ≤ 1 → |heatQ ev coef r t| ≤ C * t ^ β)
    (s : ℂ) (hs : max (s0 / 2) ((r : ℝ) + 1) < s.re) :
    zetaCont ev coef r s = zetaSeries ev s := by
  have hs1 : s0 / 2 < s.re := lt_of_le_of_lt (le_max_left _ _) hs
  have hs2 : (r : ℝ) + 1 < s.re := lt_of_le_of_lt (le_max_right _ _) hs
  have hw0 : 0 < s.re := by linarith
  obtain ⟨mlow, hm0, hm⟩ := exists_sq_lower_bound ev h0 s0 hs0 hW
  have hc0 : MellinConvergent
      (fun t => (((Ioc (0 : ℝ) 1).indicator (heatQ ev coef r) t : ℝ) : ℂ)) s :=
    mellinConvergent_of_isBigO_rpow_exp one_pos
      (IntegrableOn.locallyIntegrableOn (Integrable.ofReal
        (integrableOn_indicator_heatQ ev h0 s0 hs0 hW coef r C β hβ hQ)))
      (isBigO_part0_top ev coef r) (isBigO_part0_bot ev coef r C β hQ) (by linarith)
  have hc1 : MellinConvergent (fun t => (((Ioi (1 : ℝ)).indicator (heatK ev) t : ℝ) : ℂ)) s :=
    mellinConvergent_of_isBigO_rpow_exp hm0
      (IntegrableOn.locallyIntegrableOn (Integrable.ofReal
        (integrableOn_indicator_heatK ev h0 s0 hs0 hW mlow hm0 hm)))
      (isBigO_part1_top ev h0 s0 hs0 hW mlow hm) (isBigO_part1_bot ev (s.re - 1)) (by linarith)
  have hcm : ∀ m ∈ Finset.range (r + 1), HasMellin ((Ioc (0 : ℝ) 1).indicator
      (fun t : ℝ => (t : ℂ) ^ (-((m : ℂ) + 1 / 2)))) s (1 / (s + -((m : ℂ) + 1 / 2))) := by
    intro m hm
    refine hasMellin_cpow_Ioc _ ?_
    have hmr : (m : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    simp only [Complex.neg_re, Complex.add_re, Complex.natCast_re, Complex.div_ofNat_re,
      Complex.one_re]
    linarith
  have hpt : ∀ t ∈ Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) • ((heatK ev t : ℝ) : ℂ) =
      ((t : ℂ) ^ (s - 1) • (((Ioc (0 : ℝ) 1).indicator (heatQ ev coef r) t : ℝ) : ℂ) +
        ∑ m ∈ Finset.range (r + 1), (coef m : ℂ) * ((t : ℂ) ^ (s - 1) •
          (Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ (-((m : ℂ) + 1 / 2))) t)) +
        (t : ℂ) ^ (s - 1) • (((Ioi (1 : ℝ)).indicator (heatK ev) t : ℝ) : ℂ) := by
    intro t ht
    have ht0 : 0 < t := ht
    rcases le_or_lt t 1 with ht1 | ht1
    · have hmem : t ∈ Ioc (0 : ℝ) 1 := ⟨ht0, ht1⟩
      have hnot : t ∉ Ioi (1 : ℝ) := fun h => absurd ht1 (not_le.mpr h)
      simp only [Set.indicator_of_mem hmem, Set.indicator_of_not_mem hnot, Complex.ofReal_zero,
        smul_zero, add_zero, smul_eq_mul]
      have hS : ((heatS coef r t : ℝ) : ℂ) = ∑ m ∈ Finset.range (r + 1),
          (coef m : ℂ) * (t : ℂ) ^ (-((m : ℂ) + 1 / 2)) := by
        unfold heatS
        push_cast
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← ofReal_rpow_heat t ht0 m]
      unfold heatQ
      rw [Complex.ofReal_sub, hS]
      have h2 : ∑ m ∈ Finset.range (r + 1), (coef m : ℂ) * ((t : ℂ) ^ (s - 1) *
          (t : ℂ) ^ (-((m : ℂ) + 1 / 2))) =
          (t : ℂ) ^ (s - 1) * ∑ m ∈ Finset.range (r + 1),
            (coef m : ℂ) * (t : ℂ) ^ (-((m : ℂ) + 1 / 2)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
      rw [h2]
      ring
    · have hnot : t ∉ Ioc (0 : ℝ) 1 := fun h => absurd h.2 (not_le.mpr ht1)
      have hmem : t ∈ Ioi (1 : ℝ) := ht1
      simp only [Set.indicator_of_mem hmem, Set.indicator_of_not_mem hnot, Complex.ofReal_zero,
        smul_zero, mul_zero, Finset.sum_const_zero, zero_add]
  have hint_m : ∀ m ∈ Finset.range (r + 1), Integrable (fun t : ℝ => (coef m : ℂ) *
      ((t : ℂ) ^ (s - 1) •
        (Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ (-((m : ℂ) + 1 / 2))) t))
      (volume.restrict (Ioi 0)) :=
    fun m hm => Integrable.const_mul (hcm m hm).1 _
  have hmel : mellin (fun t => (heatK ev t : ℂ)) s =
      zetaPart0 ev coef r s + zetaPoles coef r s + zetaPart1 ev s := by
    have hA : Integrable (fun t : ℝ => (t : ℂ) ^ (s - 1) •
        (((Ioc (0 : ℝ) 1).indicator (heatQ ev coef r) t : ℝ) : ℂ)) (volume.restrict (Ioi 0)) :=
      hc0
    have hB : Integrable (fun t : ℝ => ∑ m ∈ Finset.range (r + 1), (coef m : ℂ) *
        ((t : ℂ) ^ (s - 1) •
          (Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ (-((m : ℂ) + 1 / 2))) t))
        (volume.restrict (Ioi 0)) :=
      integrable_finset_sum _ hint_m
    have hAB : Integrable (fun t : ℝ => (t : ℂ) ^ (s - 1) •
        (((Ioc (0 : ℝ) 1).indicator (heatQ ev coef r) t : ℝ) : ℂ) +
        ∑ m ∈ Finset.range (r + 1), (coef m : ℂ) * ((t : ℂ) ^ (s - 1) •
          (Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ (-((m : ℂ) + 1 / 2))) t))
        (volume.restrict (Ioi 0)) :=
      hA.add hB
    have hC : Integrable (fun t : ℝ => (t : ℂ) ^ (s - 1) •
        (((Ioi (1 : ℝ)).indicator (heatK ev) t : ℝ) : ℂ)) (volume.restrict (Ioi 0)) :=
      hc1
    rw [mellin, setIntegral_congr_fun measurableSet_Ioi hpt, integral_add hAB hC,
      integral_add hA hB, integral_finset_sum _ hint_m]
    unfold zetaPart0 zetaPart1 zetaPoles mellin
    congr 2
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [integral_const_mul]
    have h := (hcm m hm).2
    rw [mellin] at h
    rw [h, sub_eq_add_neg, mul_one_div]
  unfold zetaCont
  rw [← hmel, mellin_heatK ev h0 s0 hs0 hW s hs1, ← mul_assoc,
    inv_mul_cancel₀ (Complex.Gamma_ne_zero_of_re_pos hw0), one_mul]

/-! ## Equation (3.34) on the strip `-β < Re s < 1/2` -/

lemma re_heat_exponent_lt (s : ℂ) (hs : s.re < 1 / 2) (m : ℕ) :
    (s - 1 + -((m : ℂ) + 1 / 2)).re < -1 := by
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.one_re,
    Complex.natCast_re, Complex.div_ofNat_re]
  have : (0 : ℝ) ≤ m := m.cast_nonneg
  linarith

lemma integrable_indicator_cpow_heat (s : ℂ) (hs : s.re < 1 / 2) (m : ℕ) :
    Integrable ((Ioi (1 : ℝ)).indicator fun t : ℝ => (t : ℂ) ^ (s - 1 + -((m : ℂ) + 1 / 2)))
      heatMeasure :=
  ((integrableOn_Ioi_cpow_of_lt (re_heat_exponent_lt s hs m) one_pos).integrable_indicator
    measurableSet_Ioi).restrict

lemma integral_indicator_cpow_heat (s : ℂ) (hs : s.re < 1 / 2) (m : ℕ) :
    ∫ t, (Ioi (1 : ℝ)).indicator (fun t : ℝ => (t : ℂ) ^ (s - 1 + -((m : ℂ) + 1 / 2))) t
      ∂heatMeasure = -(1 / (s - ((m : ℂ) + 1 / 2))) := by
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi zero_le_one),
    integral_Ioi_cpow_of_lt (re_heat_exponent_lt s hs m) one_pos, Complex.ofReal_one,
    Complex.one_cpow, show s - 1 + -((m : ℂ) + 1 / 2) + 1 = s - ((m : ℂ) + 1 / 2) by ring,
    neg_div]

lemma cpow_smul_heatQ_decomp (ev : ℕ → ℝ) (coef : ℕ → ℝ) (r : ℕ) (s : ℂ) (t : ℝ)
    (ht : 0 < t) :
    (t : ℂ) ^ (s - 1) • ((heatQ ev coef r t : ℝ) : ℂ) =
      (t : ℂ) ^ (s - 1) • (((Ioc (0 : ℝ) 1).indicator (heatQ ev coef r) t : ℝ) : ℂ) +
        (t : ℂ) ^ (s - 1) • (((Ioi (1 : ℝ)).indicator (heatK ev) t : ℝ) : ℂ) -
      ∑ m ∈ Finset.range (r + 1), (coef m : ℂ) *
        (Ioi (1 : ℝ)).indicator (fun t : ℝ => (t : ℂ) ^ (s - 1 + -((m : ℂ) + 1 / 2))) t := by
  rcases le_or_lt t 1 with ht1 | ht1
  · have hmem : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, ht1⟩
    have hnot : t ∉ Ioi (1 : ℝ) := fun h => absurd ht1 (not_le.mpr h)
    simp only [Set.indicator_of_mem hmem, Set.indicator_of_not_mem hnot, Complex.ofReal_zero,
      smul_zero, mul_zero, add_zero, Finset.sum_const_zero, sub_zero]
  · have hnot : t ∉ Ioc (0 : ℝ) 1 := fun h => absurd h.2 (not_le.mpr ht1)
    have hmem : t ∈ Ioi (1 : ℝ) := ht1
    simp only [Set.indicator_of_mem hmem, Set.indicator_of_not_mem hnot, Complex.ofReal_zero,
      smul_zero, smul_eq_mul, mul_zero, zero_add]
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hS : ((heatS coef r t : ℝ) : ℂ) = ∑ m ∈ Finset.range (r + 1),
        (coef m : ℂ) * (t : ℂ) ^ (-((m : ℂ) + 1 / 2)) := by
      unfold heatS
      push_cast
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← ofReal_rpow_heat t ht m]
    unfold heatQ
    rw [Complex.ofReal_sub, hS, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Complex.cpow_add _ _ htc]
    ring

/-- **Equation (3.34).** On the strip `-β < Re s < 1/2` the numerator of the continuation is
the Mellin transform of `Q`: `Γ(s) ζ(s) = ∫_0^∞ t^{s-1} Q(t) dt`. -/
theorem zetaParts_eq_mellin_heatQ (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0) (s0 : ℝ) (hs0 : 0 < s0)
    (hW : Summable fun k => (|ev k| ^ s0)⁻¹) (coef : ℕ → ℝ) (r : ℕ) (C β : ℝ) (hβ : 0 < β)
    (hQ : ∀ t, 0 < t → t ≤ 1 → |heatQ ev coef r t| ≤ C * t ^ β)
    (s : ℂ) (hs1 : -β < s.re) (hs2 : s.re < 1 / 2) :
    zetaPart0 ev coef r s + zetaPoles coef r s + zetaPart1 ev s =
      mellin (fun t => (heatQ ev coef r t : ℂ)) s := by
  obtain ⟨mlow, hm0, hm⟩ := exists_sq_lower_bound ev h0 s0 hs0 hW
  have hc0 : MellinConvergent
      (fun t => (((Ioc (0 : ℝ) 1).indicator (heatQ ev coef r) t : ℝ) : ℂ)) s :=
    mellinConvergent_of_isBigO_rpow_exp one_pos
      (IntegrableOn.locallyIntegrableOn (Integrable.ofReal
        (integrableOn_indicator_heatQ ev h0 s0 hs0 hW coef r C β hβ hQ)))
      (isBigO_part0_top ev coef r) (isBigO_part0_bot ev coef r C β hQ) hs1
  have hc1 : MellinConvergent (fun t => (((Ioi (1 : ℝ)).indicator (heatK ev) t : ℝ) : ℂ)) s :=
    mellinConvergent_of_isBigO_rpow_exp hm0
      (IntegrableOn.locallyIntegrableOn (Integrable.ofReal
        (integrableOn_indicator_heatK ev h0 s0 hs0 hW mlow hm0 hm)))
      (isBigO_part1_top ev h0 s0 hs0 hW mlow hm) (isBigO_part1_bot ev (s.re - 1)) (by linarith)
  have hA : Integrable (fun t : ℝ => (t : ℂ) ^ (s - 1) •
      (((Ioc (0 : ℝ) 1).indicator (heatQ ev coef r) t : ℝ) : ℂ)) heatMeasure := hc0
  have hB : Integrable (fun t : ℝ => (t : ℂ) ^ (s - 1) •
      (((Ioi (1 : ℝ)).indicator (heatK ev) t : ℝ) : ℂ)) heatMeasure := hc1
  have hAB : Integrable (fun t : ℝ => (t : ℂ) ^ (s - 1) •
      (((Ioc (0 : ℝ) 1).indicator (heatQ ev coef r) t : ℝ) : ℂ) +
      (t : ℂ) ^ (s - 1) • (((Ioi (1 : ℝ)).indicator (heatK ev) t : ℝ) : ℂ)) heatMeasure :=
    hA.add hB
  have hSm : ∀ m ∈ Finset.range (r + 1), Integrable (fun t : ℝ => (coef m : ℂ) *
      (Ioi (1 : ℝ)).indicator (fun t : ℝ => (t : ℂ) ^ (s - 1 + -((m : ℂ) + 1 / 2))) t)
      heatMeasure :=
    fun m _ => (integrable_indicator_cpow_heat s hs2 m).const_mul _
  have hS : Integrable (fun t : ℝ => ∑ m ∈ Finset.range (r + 1), (coef m : ℂ) *
      (Ioi (1 : ℝ)).indicator (fun t : ℝ => (t : ℂ) ^ (s - 1 + -((m : ℂ) + 1 / 2))) t)
      heatMeasure :=
    integrable_finset_sum _ hSm
  have hpole : ∀ m ∈ Finset.range (r + 1), ∫ t, (coef m : ℂ) *
      (Ioi (1 : ℝ)).indicator (fun t : ℝ => (t : ℂ) ^ (s - 1 + -((m : ℂ) + 1 / 2))) t
      ∂heatMeasure = -((coef m : ℂ) / (s - ((m : ℂ) + 1 / 2))) := fun m _ => by
    rw [integral_const_mul, integral_indicator_cpow_heat s hs2 m, mul_neg, mul_one_div]
  have hpt : ∀ t ∈ Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) • ((heatQ ev coef r t : ℝ) : ℂ) =
      (t : ℂ) ^ (s - 1) • (((Ioc (0 : ℝ) 1).indicator (heatQ ev coef r) t : ℝ) : ℂ) +
        (t : ℂ) ^ (s - 1) • (((Ioi (1 : ℝ)).indicator (heatK ev) t : ℝ) : ℂ) -
      ∑ m ∈ Finset.range (r + 1), (coef m : ℂ) *
        (Ioi (1 : ℝ)).indicator (fun t : ℝ => (t : ℂ) ^ (s - 1 + -((m : ℂ) + 1 / 2))) t :=
    fun t ht => cpow_smul_heatQ_decomp ev coef r s t ht
  rw [mellin, setIntegral_congr_fun measurableSet_Ioi hpt, integral_sub hAB hS,
    integral_add hA hB, integral_finset_sum _ hSm, Finset.sum_congr rfl hpole,
    Finset.sum_neg_distrib]
  unfold zetaPart0 zetaPart1 zetaPoles mellin
  ring

/-- Equation (3.34) for the continuation itself, away from the poles of `Γ`. -/
theorem gamma_mul_zetaCont (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0) (s0 : ℝ) (hs0 : 0 < s0)
    (hW : Summable fun k => (|ev k| ^ s0)⁻¹) (coef : ℕ → ℝ) (r : ℕ) (C β : ℝ) (hβ : 0 < β)
    (hQ : ∀ t, 0 < t → t ≤ 1 → |heatQ ev coef r t| ≤ C * t ^ β)
    (s : ℂ) (hs1 : -β < s.re) (hs2 : s.re < 1 / 2) (hΓ : ∀ m : ℕ, s ≠ -m) :
    Complex.Gamma s * zetaCont ev coef r s = mellin (fun t => (heatQ ev coef r t : ℂ)) s := by
  unfold zetaCont
  rw [← mul_assoc, mul_inv_cancel₀ (Complex.Gamma_ne_zero hΓ), one_mul,
    zetaParts_eq_mellin_heatQ ev h0 s0 hs0 hW coef r C β hβ hQ s hs1 hs2]

/-! ## The value and the derivative at `s = 0` -/

/-- `1/Γ` vanishes at `0` with derivative `1`. -/
lemma hasDerivAt_inv_Gamma_zero : HasDerivAt (fun s : ℂ => (Complex.Gamma s)⁻¹) 1 0 := by
  have hg : DifferentiableAt ℂ (fun s : ℂ => (Complex.Gamma (s + 1))⁻¹) 0 :=
    (Complex.differentiable_one_div_Gamma.comp (differentiable_id.add_const 1)) 0
  have hd := (hasDerivAt_id (0 : ℂ)).mul hg.hasDerivAt
  have heq : (fun s : ℂ => (Complex.Gamma s)⁻¹) = fun s => id s * (Complex.Gamma (s + 1))⁻¹ :=
    funext Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one
  rw [heq]
  convert hd using 1
  simp

lemma cpow_zero_sub_one_smul (t x : ℝ) :
    (t : ℂ) ^ ((0 : ℂ) - 1) • (x : ℂ) = ((t⁻¹ * x : ℝ) : ℂ) := by
  rw [zero_sub, Complex.cpow_neg_one, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv]

lemma mellin_zero_ofReal (f : ℝ → ℝ) :
    mellin (fun t => (f t : ℂ)) 0 = ((∫ t, t⁻¹ * f t ∂heatMeasure : ℝ) : ℂ) := by
  rw [mellin, ← integral_complex_ofReal]
  simp only [cpow_zero_sub_one_smul]

lemma integrable_of_integrable_ofReal {μ : Measure ℝ} {g : ℝ → ℝ}
    (h : Integrable (fun t => (g t : ℂ)) μ) : Integrable g μ := by
  simpa using h.re

lemma integrable_indicator_rpow_heat (m : ℕ) :
    Integrable ((Ioi (1 : ℝ)).indicator fun t : ℝ => t ^ (-((m : ℝ) + 1 / 2) - 1))
      heatMeasure :=
  ((integrableOn_Ioi_rpow_of_lt (by have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith)
    one_pos).integrable_indicator measurableSet_Ioi).restrict

lemma integral_indicator_rpow_heat (m : ℕ) :
    ∫ t, (Ioi (1 : ℝ)).indicator (fun t : ℝ => t ^ (-((m : ℝ) + 1 / 2) - 1)) t ∂heatMeasure =
      1 / ((m : ℝ) + 1 / 2) := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 / 2 := by positivity
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi zero_le_one),
    integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow,
    show -((m : ℝ) + 1 / 2) - 1 + 1 = -((m : ℝ) + 1 / 2) by ring, div_neg, neg_div, neg_neg]

/-- Splitting `Q(t)/t` at `t = 1`. -/
lemma heatQ_div_decomp (ev : ℕ → ℝ) (coef : ℕ → ℝ) (r : ℕ) (t : ℝ) (ht : 0 < t) :
    t⁻¹ * heatQ ev coef r t =
      t⁻¹ * (Ioc (0 : ℝ) 1).indicator (heatQ ev coef r) t +
        t⁻¹ * (Ioi (1 : ℝ)).indicator (heatK ev) t -
      ∑ m ∈ Finset.range (r + 1), coef m *
        (Ioi (1 : ℝ)).indicator (fun t : ℝ => t ^ (-((m : ℝ) + 1 / 2) - 1)) t := by
  rcases le_or_lt t 1 with ht1 | ht1
  · have hmem : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, ht1⟩
    have hnot : t ∉ Ioi (1 : ℝ) := fun h => absurd ht1 (not_le.mpr h)
    simp only [Set.indicator_of_mem hmem, Set.indicator_of_not_mem hnot, mul_zero, add_zero,
      Finset.sum_const_zero, sub_zero]
  · have hnot : t ∉ Ioc (0 : ℝ) 1 := fun h => absurd h.2 (not_le.mpr ht1)
    have hmem : t ∈ Ioi (1 : ℝ) := ht1
    simp only [Set.indicator_of_mem hmem, Set.indicator_of_not_mem hnot, mul_zero, zero_add]
    unfold heatQ heatS
    rw [mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Real.rpow_sub_one ht.ne']
    ring

theorem integrable_part0_div (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0) (s0 : ℝ) (hs0 : 0 < s0)
    (hW : Summable fun k => (|ev k| ^ s0)⁻¹) (coef : ℕ → ℝ) (r : ℕ) (C β : ℝ) (hβ : 0 < β)
    (hQ : ∀ t, 0 < t → t ≤ 1 → |heatQ ev coef r t| ≤ C * t ^ β) :
    Integrable (fun t => t⁻¹ * (Ioc (0 : ℝ) 1).indicator (heatQ ev coef r) t) heatMeasure := by
  have hc : MellinConvergent
      (fun t => (((Ioc (0 : ℝ) 1).indicator (heatQ ev coef r) t : ℝ) : ℂ)) 0 :=
    mellinConvergent_of_isBigO_rpow_exp one_pos
      (IntegrableOn.locallyIntegrableOn (Integrable.ofReal
        (integrableOn_indicator_heatQ ev h0 s0 hs0 hW coef r C β hβ hQ)))
      (isBigO_part0_top ev coef r) (isBigO_part0_bot ev coef r C β hQ)
      (by rw [Complex.zero_re]; linarith)
  unfold MellinConvergent IntegrableOn at hc
  simp only [cpow_zero_sub_one_smul] at hc
  exact integrable_of_integrable_ofReal hc

theorem integrable_part1_div (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0) (s0 : ℝ) (hs0 : 0 < s0)
    (hW : Summable fun k => (|ev k| ^ s0)⁻¹) :
    Integrable (fun t => t⁻¹ * (Ioi (1 : ℝ)).indicator (heatK ev) t) heatMeasure := by
  obtain ⟨mlow, hm0, hm⟩ := exists_sq_lower_bound ev h0 s0 hs0 hW
  have hc : MellinConvergent (fun t => (((Ioi (1 : ℝ)).indicator (heatK ev) t : ℝ) : ℂ)) 0 :=
    mellinConvergent_of_isBigO_rpow_exp hm0
      (IntegrableOn.locallyIntegrableOn (Integrable.ofReal
        (integrableOn_indicator_heatK ev h0 s0 hs0 hW mlow hm0 hm)))
      (isBigO_part1_top ev h0 s0 hs0 hW mlow hm) (isBigO_part1_bot ev (-1))
      (by rw [Complex.zero_re]; norm_num)
  unfold MellinConvergent IntegrableOn at hc
  simp only [cpow_zero_sub_one_smul] at hc
  exact integrable_of_integrable_ofReal hc

/-- Under the hypotheses of Proposition 3.4, `Q(t)/t` is integrable on `(0, ∞)`. -/
theorem integrable_heatQ_div (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0) (s0 : ℝ) (hs0 : 0 < s0)
    (hW : Summable fun k => (|ev k| ^ s0)⁻¹) (coef : ℕ → ℝ) (r : ℕ) (C β : ℝ) (hβ : 0 < β)
    (hQ : ∀ t, 0 < t → t ≤ 1 → |heatQ ev coef r t| ≤ C * t ^ β) :
    Integrable (fun t => t⁻¹ * heatQ ev coef r t) heatMeasure := by
  have hA := integrable_part0_div ev h0 s0 hs0 hW coef r C β hβ hQ
  have hB := integrable_part1_div ev h0 s0 hs0 hW
  have hS : Integrable (fun t => ∑ m ∈ Finset.range (r + 1), coef m *
      (Ioi (1 : ℝ)).indicator (fun t : ℝ => t ^ (-((m : ℝ) + 1 / 2) - 1)) t) heatMeasure :=
    integrable_finset_sum _ fun m _ => (integrable_indicator_rpow_heat m).const_mul _
  refine ((hA.add hB).sub hS).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (heatQ_div_decomp ev coef r t ht).symm

theorem integral_heatQ_div_eq (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0) (s0 : ℝ) (hs0 : 0 < s0)
    (hW : Summable fun k => (|ev k| ^ s0)⁻¹) (coef : ℕ → ℝ) (r : ℕ) (C β : ℝ) (hβ : 0 < β)
    (hQ : ∀ t, 0 < t → t ≤ 1 → |heatQ ev coef r t| ≤ C * t ^ β) :
    ∫ t, t⁻¹ * heatQ ev coef r t ∂heatMeasure =
      (∫ t, t⁻¹ * (Ioc (0 : ℝ) 1).indicator (heatQ ev coef r) t ∂heatMeasure) +
        (∫ t, t⁻¹ * (Ioi (1 : ℝ)).indicator (heatK ev) t ∂heatMeasure) -
      ∑ m ∈ Finset.range (r + 1), coef m / ((m : ℝ) + 1 / 2) := by
  have hA := integrable_part0_div ev h0 s0 hs0 hW coef r C β hβ hQ
  have hB := integrable_part1_div ev h0 s0 hs0 hW
  have hAB : Integrable (fun t => t⁻¹ * (Ioc (0 : ℝ) 1).indicator (heatQ ev coef r) t +
      t⁻¹ * (Ioi (1 : ℝ)).indicator (heatK ev) t) heatMeasure := hA.add hB
  have hSm : ∀ m ∈ Finset.range (r + 1), Integrable (fun t => coef m *
      (Ioi (1 : ℝ)).indicator (fun t : ℝ => t ^ (-((m : ℝ) + 1 / 2) - 1)) t) heatMeasure :=
    fun m _ => (integrable_indicator_rpow_heat m).const_mul _
  have hS : Integrable (fun t => ∑ m ∈ Finset.range (r + 1), coef m *
      (Ioi (1 : ℝ)).indicator (fun t : ℝ => t ^ (-((m : ℝ) + 1 / 2) - 1)) t) heatMeasure :=
    integrable_finset_sum _ hSm
  have hcongr : (fun t => t⁻¹ * heatQ ev coef r t) =ᵐ[heatMeasure] fun t =>
      t⁻¹ * (Ioc (0 : ℝ) 1).indicator (heatQ ev coef r) t +
        t⁻¹ * (Ioi (1 : ℝ)).indicator (heatK ev) t -
      ∑ m ∈ Finset.range (r + 1), coef m *
        (Ioi (1 : ℝ)).indicator (fun t : ℝ => t ^ (-((m : ℝ) + 1 / 2) - 1)) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact heatQ_div_decomp ev coef r t ht
  rw [integral_congr_ae hcongr, integral_sub hAB hS, integral_add hA hB,
    integral_finset_sum _ hSm]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_const_mul, integral_indicator_rpow_heat, mul_one_div]

/-- The holomorphic numerator of `zetaCont` at `s = 0` is `∫_0^∞ Q(t) dt/t`. -/
theorem zetaParts_zero (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0) (s0 : ℝ) (hs0 : 0 < s0)
    (hW : Summable fun k => (|ev k| ^ s0)⁻¹) (coef : ℕ → ℝ) (r : ℕ) (C β : ℝ) (hβ : 0 < β)
    (hQ : ∀ t, 0 < t → t ≤ 1 → |heatQ ev coef r t| ≤ C * t ^ β) :
    zetaPart0 ev coef r 0 + zetaPoles coef r 0 + zetaPart1 ev 0 =
      ((∫ t, t⁻¹ * heatQ ev coef r t ∂heatMeasure : ℝ) : ℂ) := by
  have hpole : ∀ m ∈ Finset.range (r + 1), (coef m : ℂ) / (0 - ((m : ℂ) + 1 / 2)) =
      -((coef m : ℂ) / ((m : ℂ) + 1 / 2)) := fun m _ => by rw [zero_sub, div_neg]
  unfold zetaPart0 zetaPart1 zetaPoles
  rw [mellin_zero_ofReal, mellin_zero_ofReal, Finset.sum_congr rfl hpole,
    Finset.sum_neg_distrib, integral_heatQ_div_eq ev h0 s0 hs0 hW coef r C β hβ hQ,
    Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_sum]
  simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  ring

/-- `zetaCont` has derivative `∫_0^∞ Q(t) dt/t` at `s = 0`. -/
theorem hasDerivAt_zetaCont_zero (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0) (s0 : ℝ) (hs0 : 0 < s0)
    (hW : Summable fun k => (|ev k| ^ s0)⁻¹) (coef : ℕ → ℝ) (r : ℕ) (C β : ℝ) (hβ : 0 < β)
    (hQ : ∀ t, 0 < t → t ≤ 1 → |heatQ ev coef r t| ≤ C * t ^ β) :
    HasDerivAt (zetaCont ev coef r) ((∫ t, t⁻¹ * heatQ ev coef r t ∂heatMeasure : ℝ) : ℂ) 0 := by
  have hR : DifferentiableAt ℂ
      (fun s => zetaPart0 ev coef r s + zetaPoles coef r s + zetaPart1 ev s) 0 :=
    ((differentiableAt_zetaPart0 ev h0 s0 hs0 hW coef r C β hβ hQ 0
        (by rw [Complex.zero_re]; linarith)).add
      (differentiableAt_zetaPoles coef r β 0 (zero_mem_zetaDomain β hβ))).add
      (differentiableAt_zetaPart1 ev h0 s0 hs0 hW 0)
  have hd := hasDerivAt_inv_Gamma_zero.mul hR.hasDerivAt
  simp only [Complex.Gamma_zero, inv_zero, zero_mul, add_zero, one_mul] at hd
  rw [zetaParts_zero ev h0 s0 hs0 hW coef r C β hβ hQ] at hd
  exact hd

/-- **Proposition 3.4, equation (3.34).** Let `G` be holomorphic on the slit half-plane
`zetaDomain β` and equal to `ζ_{D²}(s) = ∑ λ_k^{-2s}` on some right half-plane. Then
`ζ'_{D²}(0) = G'(0) = ∫_0^∞ Q(t) dt/t`. -/
theorem deriv_zeta_zero (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0) (s0 : ℝ) (hs0 : 0 < s0)
    (hW : Summable fun k => (|ev k| ^ s0)⁻¹) (coef : ℕ → ℝ) (r : ℕ) (C β : ℝ) (hβ : 0 < β)
    (hQ : ∀ t, 0 < t → t ≤ 1 → |heatQ ev coef r t| ≤ C * t ^ β)
    (G : ℂ → ℂ) (hG : DifferentiableOn ℂ G (zetaDomain β)) (c : ℝ)
    (hGζ : ∀ z ∈ zetaDomain β, c < z.re → G z = zetaSeries ev z) :
    deriv G 0 = ((∫ t, t⁻¹ * heatQ ev coef r t ∂heatMeasure : ℝ) : ℂ) := by
  have hF := differentiableOn_zetaCont ev h0 s0 hs0 hW coef r C β hβ hQ
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = max (max (s0 / 2) ((r : ℝ) + 1)) c := ⟨_, rfl⟩
  have hc0m : max (s0 / 2) ((r : ℝ) + 1) ≤ c0 := hc0 ▸ le_max_left _ _
  have hc0c : c ≤ c0 := hc0 ▸ le_max_right _ _
  have hc0r : (r : ℝ) + 1 ≤ c0 := le_trans (le_max_right _ _) hc0m
  have hopen : IsOpen {z : ℂ | c0 < z.re ∧ 0 < z.im} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have hsub : ∀ z ∈ {z : ℂ | c0 < z.re ∧ 0 < z.im}, z ∈ zetaDomain β := by
    intro z hz
    refine ⟨?_, Or.inl hz.2.ne'⟩
    have : (0 : ℝ) ≤ r := r.cast_nonneg
    linarith [hz.1]
  have hz0 : ((c0 + 1 : ℝ) : ℂ) + Complex.I ∈ {z : ℂ | c0 < z.re ∧ 0 < z.im} := by
    simp only [Set.mem_setOf_eq, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    constructor <;> linarith
  have hev : G =ᶠ[𝓝 (((c0 + 1 : ℝ) : ℂ) + Complex.I)] zetaCont ev coef r := by
    filter_upwards [hopen.mem_nhds hz0] with z hz
    rw [hGζ z (hsub z hz) (by linarith [hz.1]),
      zetaCont_eq_zetaSeries ev h0 s0 hs0 hW coef r C β hβ hQ z (by linarith [hz.1])]
  have heq := (hG.analyticOnNhd (isOpen_zetaDomain β)).eqOn_of_preconnected_of_eventuallyEq
    (hF.analyticOnNhd (isOpen_zetaDomain β)) (isPreconnected_zetaDomain β hβ) (hsub _ hz0) hev
  have h0ev : G =ᶠ[𝓝 0] zetaCont ev coef r :=
    Filter.eventuallyEq_of_mem ((isOpen_zetaDomain β).mem_nhds (zero_mem_zetaDomain β hβ)) heq
  rw [h0ev.deriv_eq]
  exact (hasDerivAt_zetaCont_zero ev h0 s0 hs0 hW coef r C β hβ hQ).deriv

/-- The continuation exists: `zetaCont` is holomorphic on `zetaDomain β`, agrees with the
series for `Re s > max (s₀/2) (r+1)`, and has derivative `∫_0^∞ Q(t) dt/t` at `0`. -/
theorem exists_zeta_continuation (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0) (s0 : ℝ) (hs0 : 0 < s0)
    (hW : Summable fun k => (|ev k| ^ s0)⁻¹) (coef : ℕ → ℝ) (r : ℕ) (C β : ℝ) (hβ : 0 < β)
    (hQ : ∀ t, 0 < t → t ≤ 1 → |heatQ ev coef r t| ≤ C * t ^ β) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (zetaDomain β) ∧
      (∀ z, max (s0 / 2) ((r : ℝ) + 1) < z.re → G z = zetaSeries ev z) ∧
      deriv G 0 = ((∫ t, t⁻¹ * heatQ ev coef r t ∂heatMeasure : ℝ) : ℂ) :=
  ⟨zetaCont ev coef r, differentiableOn_zetaCont ev h0 s0 hs0 hW coef r C β hβ hQ,
    zetaCont_eq_zetaSeries ev h0 s0 hs0 hW coef r C β hβ hQ,
    (hasDerivAt_zetaCont_zero ev h0 s0 hs0 hW coef r C β hβ hQ).deriv⟩

/-- **Proposition 3.4.** `𝒩(D) = exp(-(1/2) ∫_0^∞ Q(t) dt/t) = (det_ζ D²)^{1/2}` with
`det_ζ D² = exp(-ζ'_{D²}(0))`. -/
theorem modulus_eq_sqrt_det_zeta (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0) (s0 : ℝ) (hs0 : 0 < s0)
    (hW : Summable fun k => (|ev k| ^ s0)⁻¹) (coef : ℕ → ℝ) (r : ℕ) (C β : ℝ) (hβ : 0 < β)
    (hQ : ∀ t, 0 < t → t ≤ 1 → |heatQ ev coef r t| ≤ C * t ^ β)
    (G : ℂ → ℂ) (hG : DifferentiableOn ℂ G (zetaDomain β)) (c : ℝ)
    (hGζ : ∀ z ∈ zetaDomain β, c < z.re → G z = zetaSeries ev z) :
    Real.exp (-(1 / 2) * ∫ t, t⁻¹ * heatQ ev coef r t ∂heatMeasure) =
      Real.sqrt (Real.exp (-(deriv G 0).re)) := by
  rw [deriv_zeta_zero ev h0 s0 hs0 hW coef r C β hβ hQ G hG c hGζ, Complex.ofReal_re,
    ← Real.exp_half]
  congr 1
  ring

/-- Theorem 3.1 with Proposition 3.4 for the binomial regulators:
`Z_M → (det_ζ D²)^{1/2} exp(-iπη/2)`. -/
theorem binomialRegulator_tendsto_det_zeta (n r : ℕ) (hrn : r < n)
    (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0) (s : ℝ) (hs : 0 < s) (hsn : s < 2 * (n : ℝ))
    (hW : Summable fun k => (|ev k| ^ s)⁻¹) (C α : ℝ) (hα : -(1 / 2) < α)
    (hBF : ∀ t, 0 < t → t ≤ 1 → |heatTrace ev t| ≤ C * t ^ α) (coef : ℕ → ℝ)
    (C' β : ℝ) (hβ : 0 < β) (hQ : ∀ t, 0 < t → t ≤ 1 → |heatQ ev coef r t| ≤ C' * t ^ β)
    (G : ℂ → ℂ) (hG : DifferentiableOn ℂ G (zetaDomain β)) (c : ℝ)
    (hGζ : ∀ z ∈ zetaDomain β, c < z.re → G z = zetaSeries ev z) :
    Tendsto (fun M : ℝ => ∏' k, groupedFactor (binomialRegulator (2 * n) (by omega))
        (fun j => coefficient (2 * n) (j.val + 1)) M (ev k)) atTop
      (𝓝 (((Real.sqrt (Real.exp (-(deriv G 0).re)) : ℝ) : ℂ) *
        unitPhase (-(Real.pi / 2) * etaHeat ev))) := by
  rw [← modulus_eq_sqrt_det_zeta ev h0 s hs hW coef r C' β hβ hQ G hG c hGζ]
  exact binomialRegulator_tendsto_product n r hrn ev h0 s hs hsn hW C α hα hBF coef
    (integrable_heatQ_div ev h0 s hs hW coef r C' β hβ hQ)

end PVEta

