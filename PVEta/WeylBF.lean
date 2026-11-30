import PVEta.NonVacuity

/-!
# From Weyl and Bismut–Freed type input to `SpectralHypotheses`

The hypotheses of the main theorem are derived from two standard inputs.

* (W) `∑_k |λ_k|^{-s} < ∞` for some `0 < s < 2Q + 1`, the summability supplied by
  the Weyl estimate (2.4) of the manuscript.
* (BF) `|T(t)| ≤ C t^α` for `0 < t ≤ 1` with `α > -1/2`, the small-time bound (2.5)
  supplied by the Bismut–Freed theorem.

Here `Q` is the number of vanishing odd regulator moments,
`∑_j c_j b_j^{2q+1} = 0` for `q < Q`. They give `H_M(t) = O(t^Q)` at small `t`,
equation (3.18). Together with `A(t) = O(t^{-(1+s)/2})` this gives the grouped
majorant (3.19), and (BF) gives the eta integrability.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology BigOperators
namespace PVEta

/-! ## Small-time behaviour of the regulator kernel -/

/-- Pointwise Taylor estimate behind (3.18). If the odd moments `∑ w_j a_j^{2i+1}`
vanish for `i < Q`, the combination `∑ w_j a_j e^{y a_j²}` is `O(|y|^Q)`. -/
lemma abs_sum_mul_exp_le {ι : Type*} (s : Finset ι) (w a : ι → ℝ) (Q : ℕ) (hQ : 0 < Q)
    (hmom : ∀ i < Q, ∑ j ∈ s, w j * a j ^ (2 * i + 1) = 0)
    (y : ℝ) (hy : ∀ j ∈ s, |y * a j ^ 2| ≤ 1) :
    |∑ j ∈ s, w j * a j * Real.exp (y * a j ^ 2)| ≤
      ((Q.succ : ℝ) / ((Q.factorial : ℝ) * Q)) * ∑ j ∈ s, |w j * a j| * |y * a j ^ 2| ^ Q := by
  have hzero : ∑ j ∈ s, w j * a j *
      ∑ i ∈ Finset.range Q, (y * a j ^ 2) ^ i / (i.factorial : ℝ) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i hi => ?_
    have h := hmom i (Finset.mem_range.mp hi)
    calc ∑ j ∈ s, w j * a j * ((y * a j ^ 2) ^ i / (i.factorial : ℝ))
        = y ^ i / (i.factorial : ℝ) * ∑ j ∈ s, w j * a j ^ (2 * i + 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = 0 := by rw [h, mul_zero]
  calc |∑ j ∈ s, w j * a j * Real.exp (y * a j ^ 2)|
      = |∑ j ∈ s, w j * a j * (Real.exp (y * a j ^ 2) -
          ∑ i ∈ Finset.range Q, (y * a j ^ 2) ^ i / (i.factorial : ℝ))| := by
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, hzero, sub_zero]
    _ ≤ ∑ j ∈ s, |w j * a j * (Real.exp (y * a j ^ 2) -
          ∑ i ∈ Finset.range Q, (y * a j ^ 2) ^ i / (i.factorial : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ s, |w j * a j| *
          (|y * a j ^ 2| ^ Q * ((Q.succ : ℝ) / ((Q.factorial : ℝ) * Q))) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (Real.exp_bound (hy j hj) hQ) (abs_nonneg _)
    _ = ((Q.succ : ℝ) / ((Q.factorial : ℝ) * Q)) *
          ∑ j ∈ s, |w j * a j| * |y * a j ^ 2| ^ Q := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring

/-- `∫_0^a e^{-tu²} du = a ∫_0^1 e^{-t v² a²} dv`. -/
lemma cutoff_eq_integral_unit (t a : ℝ) (ha : 0 < a) :
    cutoff t a = a * ∫ v in (0 : ℝ)..1, Real.exp (-t * v ^ 2 * a ^ 2) := by
  have h := intervalIntegral.integral_comp_mul_left (fun u : ℝ => Real.exp (-t * u ^ 2))
    (a := 0) (b := 1) ha.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at h
  have h2 : (∫ v in (0 : ℝ)..1, Real.exp (-t * v ^ 2 * a ^ 2)) =
      ∫ v in (0 : ℝ)..1, Real.exp (-t * (a * v) ^ 2) := by
    congr 1
    ext v
    congr 1
    ring
  rw [cutoff, ← intervalIntegral.integral_of_le ha.le, h2, h, ← mul_assoc,
    mul_inv_cancel₀ ha.ne', one_mul]

/-- The kernel as a single integral over `[0, 1]`, with the regulator terms grouped. -/
lemma Regulator.kernel_eq_integral_unit (R : Regulator) (M t : ℝ) (hM : 0 < M) :
    R.kernel M t = ∫ v in (0 : ℝ)..1,
      ∑ j, R.weight j * (R.scale j * M) * Real.exp (-t * v ^ 2 * (R.scale j * M) ^ 2) := by
  have hcont : ∀ j, Continuous fun v : ℝ =>
      R.weight j * (R.scale j * M) * Real.exp (-t * v ^ 2 * (R.scale j * M) ^ 2) :=
    fun j => by fun_prop
  rw [intervalIntegral.integral_finset_sum fun j _ => (hcont j).intervalIntegrable 0 1]
  unfold Regulator.kernel
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cutoff_eq_integral_unit t _ (mul_pos (R.scale_pos j) hM),
    intervalIntegral.integral_const_mul]
  ring

/-- The constant in the small-time bound `|H_M(t)| ≤ K t^Q`. -/
def Regulator.taylorConst (R : Regulator) (Q : ℕ) (M : ℝ) : ℝ :=
  ((Q.succ : ℝ) / ((Q.factorial : ℝ) * Q)) *
    ∑ j, |R.weight j * (R.scale j * M)| * ((R.scale j * M) ^ 2) ^ Q

/-- Equation (3.18): if the odd moments of degree `< 2Q` vanish, then
`|H_M(t)| ≤ K t^Q` for small `t`. -/
theorem Regulator.abs_kernel_le_pow (R : Regulator) (Q : ℕ) (hQ : 0 < Q)
    (hmom : ∀ q < Q, ∑ j, R.weight j * R.scale j ^ (2 * q + 1) = 0)
    (M t : ℝ) (hM : 0 < M) (ht : 0 ≤ t) (htS : t * ∑ j, (R.scale j * M) ^ 2 ≤ 1) :
    |R.kernel M t| ≤ R.taylorConst Q M * t ^ Q := by
  have hmom' : ∀ i < Q, ∑ j, R.weight j * (R.scale j * M) ^ (2 * i + 1) = 0 := by
    intro i hi
    calc ∑ j, R.weight j * (R.scale j * M) ^ (2 * i + 1)
        = (∑ j, R.weight j * R.scale j ^ (2 * i + 1)) * M ^ (2 * i + 1) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = 0 := by rw [hmom i hi, zero_mul]
  have hta : ∀ j, t * (R.scale j * M) ^ 2 ≤ 1 := fun j =>
    le_trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun i _ => sq_nonneg (R.scale i * M)) (Finset.mem_univ j)) ht) htS
  have hbound : ∀ v ∈ Set.uIoc (0 : ℝ) 1,
      ‖∑ j, R.weight j * (R.scale j * M) * Real.exp (-t * v ^ 2 * (R.scale j * M) ^ 2)‖ ≤
        ((Q.succ : ℝ) / ((Q.factorial : ℝ) * Q)) *
          ∑ j, |R.weight j * (R.scale j * M)| * (t * (R.scale j * M) ^ 2) ^ Q := by
    intro v hv
    rw [Set.uIoc_of_le zero_le_one] at hv
    have hv2 : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
    have hyj : ∀ j, |-t * v ^ 2 * (R.scale j * M) ^ 2| ≤ t * (R.scale j * M) ^ 2 := by
      intro j
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg ht, abs_of_nonneg (sq_nonneg v),
        abs_of_nonneg (sq_nonneg (R.scale j * M))]
      nlinarith [mul_nonneg (mul_nonneg ht (sq_nonneg (R.scale j * M))) (sub_nonneg.mpr hv2)]
    have h := abs_sum_mul_exp_le Finset.univ R.weight (fun j => R.scale j * M) Q hQ
      (fun i hi => hmom' i hi) (-t * v ^ 2) (fun j _ => (hyj j).trans (hta j))
    rw [Real.norm_eq_abs]
    refine h.trans ?_
    gcongr with j hj
    exact hyj j
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one, ← R.kernel_eq_integral_unit M t hM] at hint
  refine hint.trans (le_of_eq ?_)
  simp only [Regulator.taylorConst, Finset.mul_sum, Finset.sum_mul, mul_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ## Heat-trace bounds from Weyl-type summability -/

/-- `y^a ≤ a^a e^y` for `y ≥ 0`, `a > 0`. -/
lemma rpow_le_mul_exp (y a : ℝ) (hy : 0 ≤ y) (ha : 0 < a) : y ^ a ≤ a ^ a * Real.exp y := by
  have h1 : y / a ≤ Real.exp (y / a) := by linarith [Real.add_one_le_exp (y / a)]
  have h2 : (y / a) ^ a ≤ Real.exp (y / a) ^ a :=
    Real.rpow_le_rpow (div_nonneg hy ha.le) h1 ha.le
  rw [← Real.exp_mul, show y / a * a = y by field_simp [ha.ne'], Real.div_rpow hy ha.le] at h2
  rwa [div_le_iff₀ (Real.rpow_pos_of_pos ha a), mul_comm] at h2

/-- `|λ| e^{-tλ²} ≤ a^a t^{-a} |λ|^{-s}` with `2a = 1 + s`. -/
lemma abs_mode_le_rpow (x t s a : ℝ) (hx : x ≠ 0) (ht : 0 < t) (ha : 0 < a)
    (hsa : 1 + s = 2 * a) :
    |mode x t| ≤ a ^ a * (t ^ a)⁻¹ * (|x| ^ s)⁻¹ := by
  have hax : 0 < |x| := abs_pos.mpr hx
  have hta : 0 < t ^ a := Real.rpow_pos_of_pos ht a
  have hxs : 0 < |x| ^ s := Real.rpow_pos_of_pos hax s
  have hkey : (t * x ^ 2) ^ a = t ^ a * (|x| * |x| ^ s) := by
    rw [Real.mul_rpow ht.le (sq_nonneg x), ← sq_abs x, ← Real.rpow_two,
      ← Real.rpow_mul (abs_nonneg x), show (2 : ℝ) * a = 1 + s by linarith,
      Real.rpow_add hax, Real.rpow_one]
  have h := rpow_le_mul_exp (t * x ^ 2) a (mul_nonneg ht.le (sq_nonneg x)) ha
  rw [hkey] at h
  have hE : Real.exp (t * x ^ 2) * Real.exp (-t * x ^ 2) = 1 := by
    rw [← Real.exp_add, show t * x ^ 2 + -t * x ^ 2 = 0 by ring, Real.exp_zero]
  rw [mode, abs_mul, abs_of_pos (Real.exp_pos _),
    show a ^ a * (t ^ a)⁻¹ * (|x| ^ s)⁻¹ = a ^ a / (t ^ a * |x| ^ s) by ring,
    le_div_iff₀ (mul_pos hta hxs)]
  calc |x| * Real.exp (-t * x ^ 2) * (t ^ a * |x| ^ s)
      = t ^ a * (|x| * |x| ^ s) * Real.exp (-t * x ^ 2) := by ring
    _ ≤ a ^ a * Real.exp (t * x ^ 2) * Real.exp (-t * x ^ 2) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = a ^ a := by rw [mul_assoc, hE, mul_one]

lemma summable_abs_mode_of_rpow (eigenvalue : ℕ → ℝ) (h0 : ∀ k, eigenvalue k ≠ 0)
    (s a : ℝ) (ha : 0 < a) (hsa : 1 + s = 2 * a)
    (hW : Summable fun k => (|eigenvalue k| ^ s)⁻¹) (t : ℝ) (ht : 0 < t) :
    Summable fun k => |mode (eigenvalue k) t| :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun k => abs_mode_le_rpow _ t s a (h0 k) ht ha hsa) (hW.mul_left _)

/-- `A(t) ≤ a^a t^{-a} ∑_k |λ_k|^{-s}`, so `A(t) = O(t^{-(1+s)/2})`. -/
lemma absHeatTrace_le_rpow (eigenvalue : ℕ → ℝ) (h0 : ∀ k, eigenvalue k ≠ 0)
    (s a : ℝ) (ha : 0 < a) (hsa : 1 + s = 2 * a)
    (hW : Summable fun k => (|eigenvalue k| ^ s)⁻¹) (t : ℝ) (ht : 0 < t) :
    absHeatTrace eigenvalue t ≤ a ^ a * (t ^ a)⁻¹ * ∑' k, (|eigenvalue k| ^ s)⁻¹ := by
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum (fun k => abs_mode_le_rpow _ t s a (h0 k) ht ha hsa)
    (summable_abs_mode_of_rpow eigenvalue h0 s a ha hsa hW t ht) (hW.mul_left _)

lemma summable_abs_mode_of_weyl (eigenvalue : ℕ → ℝ) (h0 : ∀ k, eigenvalue k ≠ 0)
    (s : ℝ) (hs : 0 < s) (hW : Summable fun k => (|eigenvalue k| ^ s)⁻¹) :
    ∀ t, 0 < t → Summable fun k => |mode (eigenvalue k) t| := by
  obtain ⟨a, hsa⟩ : ∃ a : ℝ, 1 + s = 2 * a := ⟨(1 + s) / 2, by ring⟩
  exact summable_abs_mode_of_rpow eigenvalue h0 s a (by linarith) hsa hW

lemma aestronglyMeasurable_heatTrace_of_summable (eigenvalue : ℕ → ℝ)
    (hsum : ∀ t, 0 < t → Summable fun k => |mode (eigenvalue k) t|) :
    AEStronglyMeasurable (heatTrace eigenvalue) heatMeasure := by
  apply aestronglyMeasurable_of_tendsto_ae (u := atTop)
    (f := fun n t => ∑ k ∈ Finset.range n, mode (eigenvalue k) t)
  · intro n
    exact (Finset.measurable_sum _ (fun k _ =>
      measurable_mode (eigenvalue k))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hsum t ht).of_abs.hasSum.tendsto_sum_nat

lemma abs_heatTrace_le (eigenvalue : ℕ → ℝ)
    (hsum : ∀ t, 0 < t → Summable fun k => |mode (eigenvalue k) t|) (t : ℝ) (ht : 0 < t) :
    |heatTrace eigenvalue t| ≤ absHeatTrace eigenvalue t := by
  have hs := hsum t ht
  rw [abs_le]
  constructor
  · rw [heatTrace, absHeatTrace, ← tsum_neg]
    exact Summable.tsum_le_tsum (fun k => neg_abs_le _) hs.neg hs.of_abs
  · exact Summable.tsum_le_tsum (fun k => le_abs_self _) hs.of_abs hs

/-! ## Integrability from power bounds on `(0, t₀]` and `(t₀, ∞)` -/

lemma integrable_heatMeasure_of_rpow_bounds (f : ℝ → ℝ) (t0 : ℝ) (ht0 : 0 < t0)
    (hf : AEStronglyMeasurable f heatMeasure)
    (C1 β1 : ℝ) (hβ1 : -1 < β1) (h1 : ∀ t, 0 < t → t ≤ t0 → |f t| ≤ C1 * t ^ β1)
    (C2 β2 : ℝ) (hβ2 : β2 < -1) (h2 : ∀ t, t0 < t → |f t| ≤ C2 * t ^ β2) :
    Integrable f heatMeasure := by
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

lemma rpow_identities (a β : ℝ) (Q : ℕ) (t : ℝ) (ht : 0 < t) :
    t ^ Q * (t ^ a)⁻¹ = t ^ ((Q : ℝ) - a) ∧
    (Real.sqrt t)⁻¹ * (t ^ a)⁻¹ = t ^ (-(1 / 2) - a) ∧
    (Real.sqrt t)⁻¹ * t ^ β = t ^ (β - 1 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.rpow_sub ht, Real.rpow_natCast, div_eq_mul_inv]
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]
    congr 1
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]
    congr 1
    ring

/-! ## The four hypotheses -/

/-- Condition 3, the grouped majorant (3.19), from (W) and moment cancellation. -/
theorem Regulator.absolute_integrable_of_weyl (R : Regulator) (Q : ℕ) (hQ : 0 < Q)
    (hmom : ∀ q < Q, ∑ j, R.weight j * R.scale j ^ (2 * q + 1) = 0)
    (eigenvalue : ℕ → ℝ) (h0 : ∀ k, eigenvalue k ≠ 0)
    (s : ℝ) (hs : 0 < s) (hsQ : s < 2 * (Q : ℝ) + 1)
    (hW : Summable fun k => (|eigenvalue k| ^ s)⁻¹) (M : ℝ) (hM : 0 < M) :
    Integrable (fun t => |R.kernel M t| * absHeatTrace eigenvalue t) heatMeasure := by
  obtain ⟨a, hsa⟩ : ∃ a : ℝ, 1 + s = 2 * a := ⟨(1 + s) / 2, by ring⟩
  have ha : 0 < a := by linarith
  have hsum := summable_abs_mode_of_rpow eigenvalue h0 s a ha hsa hW
  have hA := absHeatTrace_le_rpow eigenvalue h0 s a ha hsa hW
  have hA0 : ∀ t, 0 ≤ absHeatTrace eigenvalue t := fun t => tsum_nonneg fun _ => abs_nonneg _
  set Z := ∑' k, (|eigenvalue k| ^ s)⁻¹ with hZ
  have hmeas : AEStronglyMeasurable (fun t => |R.kernel M t| * absHeatTrace eigenvalue t)
      heatMeasure :=
    (continuous_abs.measurable.comp (R.measurable_kernel M)).aestronglyMeasurable.mul
      (aestronglyMeasurable_absHeatTrace eigenvalue hsum)
  set S := ∑ j, (R.scale j * M) ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
  set t0 := (1 + S)⁻¹ with ht0def
  have ht0 : 0 < t0 := inv_pos.mpr (by linarith)
  refine integrable_heatMeasure_of_rpow_bounds
    (fun t => |R.kernel M t| * absHeatTrace eigenvalue t) t0 ht0 hmeas
    (R.taylorConst Q M * (a ^ a * Z)) ((Q : ℝ) - a) (by linarith) ?_
    (R.bound * (Real.sqrt Real.pi / 2) * (a ^ a * Z)) (-(1 / 2) - a) (by linarith) ?_
  · intro t ht htt0
    show |(|R.kernel M t| * absHeatTrace eigenvalue t)| ≤ _
    have htS : t * S ≤ 1 := by
      have h1 : t * (1 + S) ≤ 1 :=
        calc t * (1 + S) ≤ (1 + S)⁻¹ * (1 + S) :=
              mul_le_mul_of_nonneg_right htt0 (by linarith)
          _ = 1 := inv_mul_cancel₀ (by linarith : (0 : ℝ) < 1 + S).ne'
      nlinarith
    have hK := R.abs_kernel_le_pow Q hQ hmom M t hM ht.le htS
    rw [abs_mul, abs_abs, abs_of_nonneg (hA0 t)]
    calc |R.kernel M t| * absHeatTrace eigenvalue t
        ≤ (R.taylorConst Q M * t ^ Q) * (a ^ a * (t ^ a)⁻¹ * Z) :=
          mul_le_mul hK (hA t ht) (hA0 t) ((abs_nonneg _).trans hK)
      _ = R.taylorConst Q M * (a ^ a * Z) * (t ^ Q * (t ^ a)⁻¹) := by ring
      _ = R.taylorConst Q M * (a ^ a * Z) * t ^ ((Q : ℝ) - a) := by
          rw [(rpow_identities a 0 Q t ht).1]
  · intro t ht
    show |(|R.kernel M t| * absHeatTrace eigenvalue t)| ≤ _
    have htpos : 0 < t := ht0.trans ht
    have hK : |R.kernel M t| ≤ R.bound * (Real.sqrt Real.pi / 2 * (Real.sqrt t)⁻¹) := by
      have := R.kernel_bound M t htpos
      rwa [gaussianTotal_eq, heatWeight] at this
    rw [abs_mul, abs_abs, abs_of_nonneg (hA0 t)]
    calc |R.kernel M t| * absHeatTrace eigenvalue t
        ≤ R.bound * (Real.sqrt Real.pi / 2 * (Real.sqrt t)⁻¹) * (a ^ a * (t ^ a)⁻¹ * Z) :=
          mul_le_mul hK (hA t htpos) (hA0 t) ((abs_nonneg _).trans hK)
      _ = R.bound * (Real.sqrt Real.pi / 2) * (a ^ a * Z) *
            ((Real.sqrt t)⁻¹ * (t ^ a)⁻¹) := by ring
      _ = R.bound * (Real.sqrt Real.pi / 2) * (a ^ a * Z) * t ^ (-(1 / 2) - a) := by
          rw [(rpow_identities a 0 Q t htpos).2.1]

/-- Condition 4, the eta integrability (2.5), from (W) and (BF). -/
theorem eta_integrable_of_weyl_bf (eigenvalue : ℕ → ℝ) (h0 : ∀ k, eigenvalue k ≠ 0)
    (s : ℝ) (hs : 0 < s) (hW : Summable fun k => (|eigenvalue k| ^ s)⁻¹)
    (C α : ℝ) (hα : -(1 / 2) < α)
    (hBF : ∀ t, 0 < t → t ≤ 1 → |heatTrace eigenvalue t| ≤ C * t ^ α) :
    Integrable (fun t => heatWeight t * |heatTrace eigenvalue t|) heatMeasure := by
  obtain ⟨a, hsa⟩ : ∃ a : ℝ, 1 + s = 2 * a := ⟨(1 + s) / 2, by ring⟩
  have ha : 0 < a := by linarith
  have hsum := summable_abs_mode_of_rpow eigenvalue h0 s a ha hsa hW
  have hA := absHeatTrace_le_rpow eigenvalue h0 s a ha hsa hW
  set Z := ∑' k, (|eigenvalue k| ^ s)⁻¹ with hZ
  have hmeas : AEStronglyMeasurable (fun t => heatWeight t * |heatTrace eigenvalue t|)
      heatMeasure :=
    measurable_heatWeight.aestronglyMeasurable.mul
      (continuous_abs.comp_aestronglyMeasurable
        (aestronglyMeasurable_heatTrace_of_summable eigenvalue hsum))
  refine integrable_heatMeasure_of_rpow_bounds
    (fun t => heatWeight t * |heatTrace eigenvalue t|) 1 one_pos hmeas
    C (α - 1 / 2) (by linarith) ?_ (a ^ a * Z) (-(1 / 2) - a) (by linarith) ?_
  · intro t ht ht1
    show |(heatWeight t * |heatTrace eigenvalue t|)| ≤ _
    have hw := heatWeight_nonneg t
    rw [abs_mul, abs_abs, abs_of_nonneg hw]
    calc heatWeight t * |heatTrace eigenvalue t| ≤ heatWeight t * (C * t ^ α) :=
          mul_le_mul_of_nonneg_left (hBF t ht ht1) hw
      _ = C * ((Real.sqrt t)⁻¹ * t ^ α) := by rw [heatWeight]; ring
      _ = C * t ^ (α - 1 / 2) := by rw [(rpow_identities 0 α 0 t ht).2.2]
  · intro t ht
    show |(heatWeight t * |heatTrace eigenvalue t|)| ≤ _
    have htpos : 0 < t := one_pos.trans ht
    have hw := heatWeight_nonneg t
    rw [abs_mul, abs_abs, abs_of_nonneg hw]
    calc heatWeight t * |heatTrace eigenvalue t|
        ≤ heatWeight t * (a ^ a * (t ^ a)⁻¹ * Z) :=
          mul_le_mul_of_nonneg_left ((abs_heatTrace_le eigenvalue hsum t htpos).trans
            (hA t htpos)) hw
      _ = a ^ a * Z * ((Real.sqrt t)⁻¹ * (t ^ a)⁻¹) := by rw [heatWeight]; ring
      _ = a ^ a * Z * t ^ (-(1 / 2) - a) := by rw [(rpow_identities a 0 0 t htpos).2.1]

/-- **The hypotheses of the main theorem from Weyl and Bismut–Freed type input.**
`Q` odd regulator moments vanish, `∑|λ_k|^{-s} < ∞` with `0 < s < 2Q + 1`, and
`|T(t)| ≤ C t^α` on `(0, 1]` with `α > -1/2`. -/
theorem Regulator.spectralHypotheses_of_weyl_bf (R : Regulator) (Q : ℕ) (hQ : 0 < Q)
    (hmom : ∀ q < Q, ∑ j, R.weight j * R.scale j ^ (2 * q + 1) = 0)
    (eigenvalue : ℕ → ℝ) (h0 : ∀ k, eigenvalue k ≠ 0)
    (s : ℝ) (hs : 0 < s) (hsQ : s < 2 * (Q : ℝ) + 1)
    (hW : Summable fun k => (|eigenvalue k| ^ s)⁻¹)
    (C α : ℝ) (hα : -(1 / 2) < α)
    (hBF : ∀ t, 0 < t → t ≤ 1 → |heatTrace eigenvalue t| ≤ C * t ^ α) :
    SpectralHypotheses eigenvalue R.kernel where
  nonzero := h0
  heat_summable := summable_abs_mode_of_weyl eigenvalue h0 s hs hW
  absolute_integrable := R.absolute_integrable_of_weyl Q hQ hmom eigenvalue h0 s hs hsQ hW
  eta_integrable := eta_integrable_of_weyl_bf eigenvalue h0 s hs hW C α hα hBF

/-- The main product theorem with Weyl and Bismut–Freed type hypotheses. -/
theorem Regulator.tendsto_normalized_product_of_weyl_bf (R : Regulator)
    (c : Fin R.count → ℤ) (hc : ∀ j, R.weight j = (c j : ℝ)) (Q : ℕ) (hQ : 0 < Q)
    (hmom : ∀ q < Q, ∑ j, R.weight j * R.scale j ^ (2 * q + 1) = 0)
    (eigenvalue : ℕ → ℝ) (h0 : ∀ k, eigenvalue k ≠ 0)
    (s : ℝ) (hs : 0 < s) (hsQ : s < 2 * (Q : ℝ) + 1)
    (hW : Summable fun k => (|eigenvalue k| ^ s)⁻¹)
    (C α : ℝ) (hα : -(1 / 2) < α)
    (hBF : ∀ t, 0 < t → t ≤ 1 → |heatTrace eigenvalue t| ≤ C * t ^ α) :
    Tendsto (fun M : ℝ => ∏' k, normalize (groupedFactor R c M (eigenvalue k))) atTop
      (𝓝 (unitPhase (-(Real.pi / 2) * etaHeat eigenvalue))) :=
  R.tendsto_normalized_product c hc eigenvalue
    (R.spectralHypotheses_of_weyl_bf Q hQ hmom eigenvalue h0 s hs hsQ hW C α hα hBF)

/-! ## The order-four regulator (three dimensions) -/

lemma orderFour_odd_moments :
    ∀ q < 2, ∑ j, orderFour.weight j * orderFour.scale j ^ (2 * q + 1) = 0 := by
  intro q hq
  interval_cases q <;> (dsimp only [orderFour]; norm_num [Fin.sum_univ_succ])

/-- Corollary 3.2, phase part: for the order-four regulator it suffices that
`∑|λ_k|^{-s} < ∞` for some `0 < s < 5` and `|T(t)| ≤ C t^α` on `(0,1]` with
`α > -1/2`. A three-dimensional Dirac operator satisfies both, with `s = 4` and
`α = 1/2`, by the Weyl estimate and the Bismut–Freed theorem. -/
theorem orderFour_tendsto_of_weyl_bf (eigenvalue : ℕ → ℝ) (h0 : ∀ k, eigenvalue k ≠ 0)
    (s : ℝ) (hs : 0 < s) (hs5 : s < 5) (hW : Summable fun k => (|eigenvalue k| ^ s)⁻¹)
    (C α : ℝ) (hα : -(1 / 2) < α)
    (hBF : ∀ t, 0 < t → t ≤ 1 → |heatTrace eigenvalue t| ≤ C * t ^ α) :
    Tendsto (fun M : ℝ =>
        ∏' k, normalize (groupedFactor orderFour ![-4, 6, -4, 1] M (eigenvalue k)))
      atTop (𝓝 (unitPhase (-(Real.pi / 2) * etaHeat eigenvalue))) :=
  orderFour.tendsto_normalized_product_of_weyl_bf ![-4, 6, -4, 1] orderFour_weight_int 2
    (by norm_num) orderFour_odd_moments eigenvalue h0 s hs (by norm_num; linarith) hW
    C α hα hBF

end PVEta
