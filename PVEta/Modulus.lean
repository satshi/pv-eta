import PVEta.NegativeMass

/-!
# The modulus of the PV determinant (Section 3.3, Theorem 3.1)

For a regulator with weights `c_j` and scales `b_j` (`1 ≤ j ≤ N`), together with the
physical term `c_0 = 1`, `b_0 = 0`, put

* `B_M(t) = 1 + ∑_j c_j e^{-t b_j² M²}`, equation (3.24);
* `K(t) = ∑_k e^{-tλ_k²}`, the heat trace over the given nonzero eigenvalues;
* `log|g_M(λ)| = (1/2) ∑_j c_j log(1 + (b_j M/λ)²)`.

Frullani's identity (3.25) gives `log|g_M(λ)| = -(1/2) ∫ e^{-tλ²} B_M(t) dt/t`, and summing
over the spectrum gives (3.26), `log|Z_M| = -(1/2) ∫ B_M(t) K(t) dt/t`. If
`K(t) = ∑_m a_m t^{-(m+1/2)} + Q(t)` with `Q(t)/t` integrable, the vanishing heat
moments (Lemma 3.3, (3.27)) remove the singular terms, (3.29), and dominated convergence
gives `|Z_M| → exp(-(1/2) ∫ Q(t) dt/t)`, (3.30). Combined with the phase, this is the full
limit (3.5) of Theorem 3.1 for the unnormalized product.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology BigOperators
namespace PVEta

/-! ## Definitions -/

/-- `K(t) = ∑_k e^{-tλ_k²}` over the given eigenvalues. -/
def heatK (ev : ℕ → ℝ) (t : ℝ) : ℝ := ∑' k, Real.exp (-t * ev k ^ 2)

/-- `B_M(t) = ∑_{j=0}^N c_j e^{-t m_j²}`, with the physical term `c_0 = 1`, `m_0 = 0`. -/
def Regulator.heatB (R : Regulator) (M t : ℝ) : ℝ :=
  1 + ∑ j, R.weight j * Real.exp (-t * (R.scale j * M) ^ 2)

/-- The modulus kernel `-B_M(t)/t`. -/
def Regulator.modKernel (R : Regulator) (M t : ℝ) : ℝ := -R.heatB M t / t

/-- `log |g_M(x)| = (1/2) ∑_j c_j log(1 + (b_j M / x)²)`. -/
def Regulator.logModulus (R : Regulator) (M x : ℝ) : ℝ :=
  (1 / 2) * ∑ j, R.weight j * Real.log (1 + (R.scale j * M / x) ^ 2)

/-- The subtracted heat terms `∑_{m=0}^r a_m t^{-(m+1/2)}`, equation (3.2). -/
def heatS (coef : ℕ → ℝ) (r : ℕ) (t : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (r + 1), coef m * t ^ (-((m : ℝ) + 1 / 2))

/-! ## Frullani's identity -/

lemma integral_Ioc_exp_neg_mul (t a : ℝ) (ht : 0 < t) (ha : 0 ≤ a) :
    (∫ u in Ioc 0 a, Real.exp (-t * u)) = (1 - Real.exp (-t * a)) / t := by
  rw [← intervalIntegral.integral_of_le ha,
    intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr ht.ne'), integral_exp,
    mul_zero, Real.exp_zero, smul_eq_mul, inv_neg]
  ring

lemma integrable_frullani_double (x a : ℝ) (hx : x ≠ 0) :
    Integrable (fun p : ℝ × ℝ => Real.exp (-p.1 * (x ^ 2 + p.2)))
      (heatMeasure.prod (volume.restrict (Ioc 0 a))) := by
  have hexp : Integrable (fun t : ℝ => Real.exp (-(x ^ 2) * t)) heatMeasure :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos (sq_pos_of_ne_zero hx)) 0
  have hone : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioc 0 a)) :=
    integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)
  have hmajor := hexp.mul_prod hone
  simp only [mul_one] at hmajor
  apply hmajor.mono'
  · exact (by fun_prop : Continuous _).aestronglyMeasurable
  · have ht : ∀ᵐ p : ℝ × ℝ ∂heatMeasure.prod (volume.restrict (Ioc 0 a)), 0 < p.1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
    have hu : ∀ᵐ p : ℝ × ℝ ∂heatMeasure.prod (volume.restrict (Ioc 0 a)), 0 < p.2 :=
      Measure.quasiMeasurePreserving_snd.ae
        ((ae_restrict_mem measurableSet_Ioc).mono fun u hu => hu.1)
    filter_upwards [ht, hu] with p hp hq
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_pos hp hq]

lemma laplace_inv (x u : ℝ) (hpos : 0 < x ^ 2 + u) :
    (∫ t, Real.exp (-t * (x ^ 2 + u)) ∂heatMeasure) = (x ^ 2 + u)⁻¹ := by
  have heq : (fun t : ℝ => Real.exp (-t * (x ^ 2 + u))) =
      fun t : ℝ => Real.exp (-(x ^ 2 + u) * t) := by
    funext t
    congr 1
    ring
  rw [heq, integral_exp_mul_Ioi (neg_neg_of_pos hpos) 0]
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]

lemma integral_inv_add (x a : ℝ) (hx : x ≠ 0) (ha : 0 ≤ a) :
    (∫ u in Ioc 0 a, (x ^ 2 + u)⁻¹) = Real.log (1 + a / x ^ 2) := by
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have h1 : (∫ u in (0 : ℝ)..a, (x ^ 2 + u)⁻¹) = ∫ u in (x ^ 2)..(x ^ 2 + a), u⁻¹ := by
    simpa only [add_zero] using
      intervalIntegral.integral_comp_add_left (fun u : ℝ => u⁻¹) (x ^ 2) (a := 0) (b := a)
  rw [← intervalIntegral.integral_of_le ha, h1,
    integral_inv_of_pos hx2 (by linarith : 0 < x ^ 2 + a), add_div, div_self hx2.ne']

lemma frullani_inner (x a t : ℝ) (ht : 0 < t) (ha : 0 ≤ a) :
    (∫ u in Ioc 0 a, Real.exp (-t * (x ^ 2 + u))) =
      (1 - Real.exp (-t * a)) / t * Real.exp (-t * x ^ 2) := by
  have h : ∀ u : ℝ, Real.exp (-t * (x ^ 2 + u)) = Real.exp (-t * x ^ 2) * Real.exp (-t * u) := by
    intro u
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [h]
  rw [integral_const_mul, integral_Ioc_exp_neg_mul t a ht ha]
  ring

lemma integrable_frullani (x a : ℝ) (hx : x ≠ 0) (ha : 0 ≤ a) :
    Integrable (fun t => (1 - Real.exp (-t * a)) / t * Real.exp (-t * x ^ 2)) heatMeasure := by
  refine (integrable_frullani_double x a hx).integral_prod_left.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact frullani_inner x a t ht ha

/-- **Frullani's identity**, `∫_0^∞ e^{-tx²} (1 - e^{-ta}) dt/t = log(1 + a/x²)`. -/
theorem frullani (x a : ℝ) (hx : x ≠ 0) (ha : 0 ≤ a) :
    (∫ t, (1 - Real.exp (-t * a)) / t * Real.exp (-t * x ^ 2) ∂heatMeasure) =
      Real.log (1 + a / x ^ 2) := by
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  calc (∫ t, (1 - Real.exp (-t * a)) / t * Real.exp (-t * x ^ 2) ∂heatMeasure)
      = ∫ t, (∫ u in Ioc 0 a, Real.exp (-t * (x ^ 2 + u))) ∂heatMeasure := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact (frullani_inner x a t ht ha).symm
    _ = ∫ u in Ioc 0 a, ∫ t, Real.exp (-t * (x ^ 2 + u)) ∂heatMeasure :=
        integral_integral_swap (integrable_frullani_double x a hx)
    _ = ∫ u in Ioc 0 a, (x ^ 2 + u)⁻¹ := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        exact laplace_inv x u (by linarith [hu.1])
    _ = Real.log (1 + a / x ^ 2) := integral_inv_add x a hx ha

/-! ## One eigenvalue -/

lemma Regulator.measurable_heatB (R : Regulator) (M : ℝ) : Measurable (R.heatB M) := by
  show Measurable fun t => 1 + ∑ j, R.weight j * Real.exp (-t * (R.scale j * M) ^ 2)
  exact measurable_const.add (Finset.measurable_sum _ fun j _ => by fun_prop)

lemma Regulator.measurable_modKernel (R : Regulator) (M : ℝ) : Measurable (R.modKernel M) := by
  show Measurable fun t => -R.heatB M t / t
  exact (R.measurable_heatB M).neg.div measurable_id

lemma Regulator.modKernel_eq_sum (R : Regulator) (M t : ℝ) :
    R.modKernel M t = ∑ j, R.weight j * ((1 - Real.exp (-t * (R.scale j * M) ^ 2)) / t) := by
  have h : ∑ j, R.weight j * ((1 - Real.exp (-t * (R.scale j * M) ^ 2)) / t) =
      (∑ j, R.weight j - ∑ j, R.weight j * Real.exp (-t * (R.scale j * M) ^ 2)) / t := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h, R.weight_sum]
  unfold Regulator.modKernel Regulator.heatB
  ring

/-- `log |g_M(x)| = (1/2) ∫_0^∞ (-B_M(t)/t) e^{-tx²} dt`, from Frullani's identity. -/
theorem Regulator.logModulus_eq_integral (R : Regulator) (M x : ℝ) (hx : x ≠ 0) :
    R.logModulus M x = (1 / 2) * ∫ t, R.modKernel M t * Real.exp (-t * x ^ 2) ∂heatMeasure := by
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin R.count)), Integrable (fun t =>
      R.weight j * ((1 - Real.exp (-t * (R.scale j * M) ^ 2)) / t * Real.exp (-t * x ^ 2)))
      heatMeasure := fun j _ => (integrable_frullani x _ hx (sq_nonneg _)).const_mul _
  have hfun : (fun t => R.modKernel M t * Real.exp (-t * x ^ 2)) = fun t =>
      ∑ j, R.weight j * ((1 - Real.exp (-t * (R.scale j * M) ^ 2)) / t *
        Real.exp (-t * x ^ 2)) := by
    funext t
    rw [R.modKernel_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  unfold Regulator.logModulus
  rw [hfun, integral_finset_sum _ hint]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, frullani x _ hx (sq_nonneg _), div_pow]

/-! ## Summing over the spectrum -/

lemma aestronglyMeasurable_heatK (ev : ℕ → ℝ)
    (hsum : ∀ t, 0 < t → Summable fun k => Real.exp (-t * ev k ^ 2)) :
    AEStronglyMeasurable (heatK ev) heatMeasure := by
  apply aestronglyMeasurable_of_tendsto_ae (u := atTop)
    (f := fun n t => ∑ k ∈ Finset.range n, Real.exp (-t * ev k ^ 2))
  · intro n
    exact (Finset.measurable_sum _ fun k _ => by fun_prop).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hsum t ht).hasSum.tendsto_sum_nat

lemma heatK_nonneg (ev : ℕ → ℝ) (t : ℝ) : 0 ≤ heatK ev t :=
  tsum_nonneg fun _ => (Real.exp_pos _).le

/-- Equation (3.26): `∑_λ log|g_M(λ)| = (1/2) ∫ (-B_M/t) K`. -/
theorem Regulator.hasSum_logModulus (R : Regulator) (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0)
    (hsum : ∀ t, 0 < t → Summable fun k => Real.exp (-t * ev k ^ 2)) (M : ℝ)
    (hint : Integrable (fun t => |R.modKernel M t| * heatK ev t) heatMeasure) :
    HasSum (fun k => R.logModulus M (ev k))
      ((1 / 2) * ∫ t, R.modKernel M t * heatK ev t ∂heatMeasure) := by
  have hpoint : ∀ᵐ t ∂heatMeasure, HasSum (fun k => R.modKernel M t * Real.exp (-t * ev k ^ 2))
      (R.modKernel M t * heatK ev t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hsum t ht).hasSum.mul_left _
  have hbsum : ∀ᵐ t ∂heatMeasure,
      Summable fun k => |R.modKernel M t| * Real.exp (-t * ev k ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hsum t ht).mul_left _
  have hi : Integrable (fun t => ∑' k, |R.modKernel M t| * Real.exp (-t * ev k ^ 2))
      heatMeasure := by
    simpa only [heatK, tsum_mul_left] using hint
  have h := hasSum_integral_of_dominated_convergence
    (fun k t => |R.modKernel M t| * Real.exp (-t * ev k ^ 2))
    (fun k => ((R.measurable_modKernel M).mul
      (by fun_prop : Measurable fun t : ℝ => Real.exp (-t * ev k ^ 2))).aestronglyMeasurable)
    (fun k => Eventually.of_forall fun t => by
      simp only [Real.norm_eq_abs, abs_mul, Real.abs_exp, le_refl])
    hbsum hi hpoint
  have heq : (fun k => R.logModulus M (ev k)) = fun k =>
      (1 / 2) * ∫ t, R.modKernel M t * Real.exp (-t * ev k ^ 2) ∂heatMeasure :=
    funext fun k => R.logModulus_eq_integral M (ev k) (h0 k)
  rw [heq]
  exact h.mul_left (1 / 2)

/-! ## Bounds from Weyl-type summability -/

/-- `e^{-tx²} ≤ a^a t^{-a} |x|^{-s}` with `s = 2a`. -/
lemma exp_neg_mul_sq_le_rpow (x t s a : ℝ) (hx : x ≠ 0) (ht : 0 < t) (ha : 0 < a)
    (hsa : s = 2 * a) :
    Real.exp (-t * x ^ 2) ≤ a ^ a * (t ^ a)⁻¹ * (|x| ^ s)⁻¹ := by
  have hax : 0 < |x| := abs_pos.mpr hx
  have hta : 0 < t ^ a := Real.rpow_pos_of_pos ht a
  have hxs : 0 < |x| ^ s := Real.rpow_pos_of_pos hax s
  have hkey : (t * x ^ 2) ^ a = t ^ a * |x| ^ s := by
    rw [Real.mul_rpow ht.le (sq_nonneg x), ← sq_abs x, ← Real.rpow_two,
      ← Real.rpow_mul (abs_nonneg x), hsa]
  have h := rpow_le_mul_exp (t * x ^ 2) a (mul_nonneg ht.le (sq_nonneg x)) ha
  rw [hkey] at h
  have hE : Real.exp (t * x ^ 2) * Real.exp (-t * x ^ 2) = 1 := by
    rw [← Real.exp_add, show t * x ^ 2 + -t * x ^ 2 = 0 by ring, Real.exp_zero]
  rw [show a ^ a * (t ^ a)⁻¹ * (|x| ^ s)⁻¹ = a ^ a / (t ^ a * |x| ^ s) by ring,
    le_div_iff₀ (mul_pos hta hxs)]
  calc Real.exp (-t * x ^ 2) * (t ^ a * |x| ^ s)
      = t ^ a * |x| ^ s * Real.exp (-t * x ^ 2) := by ring
    _ ≤ a ^ a * Real.exp (t * x ^ 2) * Real.exp (-t * x ^ 2) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = a ^ a := by rw [mul_assoc, hE, mul_one]

lemma summable_exp_of_weyl (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0) (s : ℝ) (hs : 0 < s)
    (hW : Summable fun k => (|ev k| ^ s)⁻¹) :
    ∀ t, 0 < t → Summable fun k => Real.exp (-t * ev k ^ 2) := by
  intro t ht
  exact Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
    (fun k => exp_neg_mul_sq_le_rpow (ev k) t s (s / 2) (h0 k) ht (by linarith) (by ring))
    (hW.mul_left _)

/-- `K(t) ≤ a^a t^{-a} ∑_k |λ_k|^{-s}` with `s = 2a`. -/
lemma heatK_le_rpow (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0) (s a : ℝ) (hs : 0 < s) (ha : 0 < a)
    (hsa : s = 2 * a) (hW : Summable fun k => (|ev k| ^ s)⁻¹) (t : ℝ) (ht : 0 < t) :
    heatK ev t ≤ a ^ a * (t ^ a)⁻¹ * ∑' k, (|ev k| ^ s)⁻¹ := by
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum (fun k => exp_neg_mul_sq_le_rpow (ev k) t s a (h0 k) ht ha hsa)
    (summable_exp_of_weyl ev h0 s hs hW t ht) (hW.mul_left _)

/-- Shared Taylor computation: if `∑ w_j = -1` and `∑ w_j a_j^q = 0` for `0 < q < P`,
then `∑_j w_j ∑_{q<P} (y a_j)^q/q! = -1`. -/
lemma sum_mul_taylor_eq {ι : Type*} (s : Finset ι) (w a : ι → ℝ) (P : ℕ) (hP : 0 < P)
    (hsum : ∑ j ∈ s, w j = -1) (hmom : ∀ q, 0 < q → q < P → ∑ j ∈ s, w j * a j ^ q = 0)
    (y : ℝ) :
    ∑ j ∈ s, w j * ∑ q ∈ Finset.range P, (y * a j) ^ q / (q.factorial : ℝ) = -1 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  obtain ⟨P', rfl⟩ : ∃ P', P = P' + 1 := ⟨P - 1, by omega⟩
  rw [Finset.sum_range_succ']
  have h1 : ∑ q ∈ Finset.range P', ∑ j ∈ s,
      w j * ((y * a j) ^ (q + 1) / ((q + 1).factorial : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun q hq => ?_
    have h := hmom (q + 1) (by omega) (by have := Finset.mem_range.mp hq; omega)
    calc ∑ j ∈ s, w j * ((y * a j) ^ (q + 1) / ((q + 1).factorial : ℝ))
        = y ^ (q + 1) / ((q + 1).factorial : ℝ) * ∑ j ∈ s, w j * a j ^ (q + 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = 0 := by rw [h, mul_zero]
  rw [h1, zero_add]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
  exact hsum

/-- If `∑ w_j = -1` and `∑ w_j a_j^q = 0` for `0 < q < P`, then
`|1 + ∑ w_j e^{y a_j}| ≤ C ∑ |w_j| |y a_j|^P` whenever every `|y a_j| ≤ 1`. -/
lemma abs_one_add_sum_mul_exp_le {ι : Type*} (s : Finset ι) (w a : ι → ℝ) (P : ℕ)
    (hP : 0 < P) (hsum : ∑ j ∈ s, w j = -1)
    (hmom : ∀ q, 0 < q → q < P → ∑ j ∈ s, w j * a j ^ q = 0)
    (y : ℝ) (hy : ∀ j ∈ s, |y * a j| ≤ 1) :
    |1 + ∑ j ∈ s, w j * Real.exp (y * a j)| ≤
      ((P.succ : ℝ) / ((P.factorial : ℝ) * P)) * ∑ j ∈ s, |w j| * |y * a j| ^ P := by
  have hzero := sum_mul_taylor_eq s w a P hP hsum hmom y
  calc |1 + ∑ j ∈ s, w j * Real.exp (y * a j)|
      = |∑ j ∈ s, w j * (Real.exp (y * a j) -
          ∑ q ∈ Finset.range P, (y * a j) ^ q / (q.factorial : ℝ))| := by
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, hzero, sub_neg_eq_add, add_comm]
    _ ≤ ∑ j ∈ s, |w j * (Real.exp (y * a j) -
          ∑ q ∈ Finset.range P, (y * a j) ^ q / (q.factorial : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ s, |w j| * (|y * a j| ^ P * ((P.succ : ℝ) / ((P.factorial : ℝ) * P))) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (Real.exp_bound (hy j hj) hP) (abs_nonneg _)
    _ = ((P.succ : ℝ) / ((P.factorial : ℝ) * P)) * ∑ j ∈ s, |w j| * |y * a j| ^ P := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring

/-- The constant in `|B_M(t)| ≤ C t^P`. -/
def Regulator.modConst (R : Regulator) (P : ℕ) (M : ℝ) : ℝ :=
  ((P.succ : ℝ) / ((P.factorial : ℝ) * P)) * ∑ j, |R.weight j| * ((R.scale j * M) ^ 2) ^ P

/-- `B_M(t) = O(t^P)` at zero when the even moments `∑_j c_j b_j^{2q}` vanish for
`0 < q < P`; for the binomial regulator `P = N/2`. -/
theorem Regulator.abs_heatB_le_pow (R : Regulator) (P : ℕ) (hP : 0 < P)
    (hmom : ∀ q, 0 < q → q < P → ∑ j, R.weight j * R.scale j ^ (2 * q) = 0)
    (M t : ℝ) (ht : 0 ≤ t) (htS : t * ∑ j, (R.scale j * M) ^ 2 ≤ 1) :
    |R.heatB M t| ≤ R.modConst P M * t ^ P := by
  have hmom' : ∀ q, 0 < q → q < P → ∑ j, R.weight j * ((R.scale j * M) ^ 2) ^ q = 0 := by
    intro q hq0 hq
    calc ∑ j, R.weight j * ((R.scale j * M) ^ 2) ^ q
        = (∑ j, R.weight j * R.scale j ^ (2 * q)) * M ^ (2 * q) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = 0 := by rw [hmom q hq0 hq, zero_mul]
  have hta : ∀ j ∈ (Finset.univ : Finset (Fin R.count)), |-t * (R.scale j * M) ^ 2| ≤ 1 := by
    intro j _
    rw [abs_mul, abs_neg, abs_of_nonneg ht, abs_of_nonneg (sq_nonneg (R.scale j * M))]
    exact le_trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun i _ => sq_nonneg (R.scale i * M)) (Finset.mem_univ j)) ht) htS
  have h := abs_one_add_sum_mul_exp_le Finset.univ R.weight (fun j => (R.scale j * M) ^ 2) P hP
    R.weight_sum hmom' (-t) hta
  refine h.trans (le_of_eq ?_)
  dsimp only
  unfold Regulator.modConst
  rw [mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [abs_mul, abs_neg, abs_of_nonneg ht, abs_of_nonneg (sq_nonneg (R.scale j * M)), mul_pow]
  ring

lemma Regulator.abs_modKernel_le (R : Regulator) (M t : ℝ) (ht : 0 < t) :
    |R.modKernel M t| ≤ (∑ j, |R.weight j|) * t⁻¹ := by
  rw [R.modKernel_eq_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have he : Real.exp (-t * (R.scale j * M) ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (R.scale j * M)])
  have h1 : |1 - Real.exp (-t * (R.scale j * M) ^ 2)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Real.exp_pos (-t * (R.scale j * M) ^ 2)]
  rw [abs_mul, abs_div, abs_of_pos ht, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (inv_nonneg.mpr ht.le) h1)
    (abs_nonneg _)

lemma Regulator.abs_heatB_le (R : Regulator) (M t : ℝ) (ht : 0 ≤ t) :
    |R.heatB M t| ≤ 1 + ∑ j, |R.weight j| := by
  unfold Regulator.heatB
  refine (abs_add_le _ _).trans (add_le_add abs_one.le
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)))
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (R.scale j * M)]))

/-- The absolute majorant for (3.26) from Weyl-type summability, `0 < s < 2P`. -/
theorem Regulator.modulus_integrable_of_weyl (R : Regulator) (P : ℕ) (hP : 0 < P)
    (hmom : ∀ q, 0 < q → q < P → ∑ j, R.weight j * R.scale j ^ (2 * q) = 0)
    (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0) (s : ℝ) (hs : 0 < s) (hsP : s < 2 * (P : ℝ))
    (hW : Summable fun k => (|ev k| ^ s)⁻¹) (M : ℝ) :
    Integrable (fun t => |R.modKernel M t| * heatK ev t) heatMeasure := by
  obtain ⟨a, hsa⟩ : ∃ a : ℝ, s = 2 * a := ⟨s / 2, by ring⟩
  have ha : 0 < a := by linarith
  have hK := heatK_le_rpow ev h0 s a hs ha hsa hW
  set Z := ∑' k, (|ev k| ^ s)⁻¹ with hZ
  have hmeas : AEStronglyMeasurable (fun t => |R.modKernel M t| * heatK ev t) heatMeasure :=
    (continuous_abs.measurable.comp (R.measurable_modKernel M)).aestronglyMeasurable.mul
      (aestronglyMeasurable_heatK ev (summable_exp_of_weyl ev h0 s hs hW))
  set S := ∑ j, (R.scale j * M) ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
  set t0 := (1 + S)⁻¹ with ht0def
  have ht0 : 0 < t0 := inv_pos.mpr (by linarith)
  refine integrable_heatMeasure_of_rpow_bounds
    (fun t => |R.modKernel M t| * heatK ev t) t0 ht0 hmeas
    (R.modConst P M * (a ^ a * Z)) ((P : ℝ) - 1 - a) (by linarith) ?_
    ((∑ j, |R.weight j|) * (a ^ a * Z)) (-1 - a) (by linarith) ?_
  · intro t ht htt0
    show |(|R.modKernel M t| * heatK ev t)| ≤ _
    have htS : t * S ≤ 1 := by
      have h1 : t * (1 + S) ≤ 1 :=
        calc t * (1 + S) ≤ (1 + S)⁻¹ * (1 + S) :=
              mul_le_mul_of_nonneg_right htt0 (by linarith)
          _ = 1 := inv_mul_cancel₀ (by linarith : (0 : ℝ) < 1 + S).ne'
      nlinarith
    have hB := R.abs_heatB_le_pow P hP hmom M t ht.le htS
    have hmk : |R.modKernel M t| ≤ R.modConst P M * t ^ ((P : ℝ) - 1) := by
      unfold Regulator.modKernel
      rw [abs_div, abs_neg, abs_of_pos ht, div_le_iff₀ ht]
      calc |R.heatB M t| ≤ R.modConst P M * t ^ P := hB
        _ = R.modConst P M * t ^ ((P : ℝ) - 1) * t := by
          rw [mul_assoc, ← Real.rpow_add_one ht.ne', sub_add_cancel, Real.rpow_natCast]
    rw [abs_mul, abs_abs, abs_of_nonneg (heatK_nonneg ev t)]
    calc |R.modKernel M t| * heatK ev t
        ≤ (R.modConst P M * t ^ ((P : ℝ) - 1)) * (a ^ a * (t ^ a)⁻¹ * Z) :=
          mul_le_mul hmk (hK t ht) (heatK_nonneg ev t) ((abs_nonneg _).trans hmk)
      _ = R.modConst P M * (a ^ a * Z) * (t ^ ((P : ℝ) - 1) * (t ^ a)⁻¹) := by ring
      _ = R.modConst P M * (a ^ a * Z) * t ^ ((P : ℝ) - 1 - a) := by
          rw [← Real.rpow_neg ht.le, ← Real.rpow_add ht, ← sub_eq_add_neg]
  · intro t ht
    show |(|R.modKernel M t| * heatK ev t)| ≤ _
    have htpos : 0 < t := ht0.trans ht
    have hmk := R.abs_modKernel_le M t htpos
    rw [abs_mul, abs_abs, abs_of_nonneg (heatK_nonneg ev t)]
    calc |R.modKernel M t| * heatK ev t
        ≤ ((∑ j, |R.weight j|) * t⁻¹) * (a ^ a * (t ^ a)⁻¹ * Z) :=
          mul_le_mul hmk (hK t htpos) (heatK_nonneg ev t) ((abs_nonneg _).trans hmk)
      _ = (∑ j, |R.weight j|) * (a ^ a * Z) * (t⁻¹ * (t ^ a)⁻¹) := by ring
      _ = (∑ j, |R.weight j|) * (a ^ a * Z) * t ^ (-1 - a) := by
          rw [← Real.rpow_neg_one t, ← Real.rpow_neg htpos.le a, ← Real.rpow_add htpos,
            ← sub_eq_add_neg]

/-! ## Vanishing heat moments (Lemma 3.3) -/

/-- The Taylor remainder `ψ_k(x) = e^{-x} - ∑_{q<k} (-x)^q/q!`. -/
def taylorRem (k : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-x) - ∑ q ∈ Finset.range k, (-x) ^ q / (q.factorial : ℝ)

lemma continuous_taylorRem (k : ℕ) : Continuous (taylorRem k) := by
  show Continuous fun x => Real.exp (-x) - ∑ q ∈ Finset.range k, (-x) ^ q / (q.factorial : ℝ)
  exact (Real.continuous_exp.comp continuous_neg).sub
    (continuous_finset_sum _ fun q _ => (continuous_neg.pow q).div_const _)

lemma abs_taylorRem_le_of_le_one (k : ℕ) (hk : 0 < k) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |taylorRem k x| ≤ ((k.succ : ℝ) / ((k.factorial : ℝ) * k)) * x ^ k := by
  have h := Real.exp_bound (x := -x) (by rw [abs_neg, abs_of_nonneg hx0]; exact hx1) hk
  rw [abs_neg, abs_of_nonneg hx0] at h
  exact h.trans (le_of_eq (mul_comm _ _))

lemma abs_taylorRem_le_of_one_le (k : ℕ) (x : ℝ) (hx : 1 ≤ x) :
    |taylorRem k x| ≤ ((k : ℝ) + 1) * x ^ (k - 1) := by
  have hx0 : 0 ≤ x := by linarith
  have hpow1 : 1 ≤ x ^ (k - 1) := one_le_pow₀ hx
  have hterm : ∀ q ∈ Finset.range k, |(-x) ^ q / (q.factorial : ℝ)| ≤ x ^ (k - 1) := by
    intro q hq
    have hq' : q ≤ k - 1 := by have := Finset.mem_range.mp hq; omega
    rw [abs_div, abs_pow, abs_neg, abs_of_nonneg hx0, Nat.abs_cast]
    calc x ^ q / (q.factorial : ℝ) ≤ x ^ q :=
          div_le_self (pow_nonneg hx0 q) (Nat.one_le_cast.mpr (Nat.factorial_pos q))
      _ ≤ x ^ (k - 1) := pow_le_pow_right₀ hx hq'
  have hexp : |Real.exp (-x)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith)
  unfold taylorRem
  calc |Real.exp (-x) - ∑ q ∈ Finset.range k, (-x) ^ q / (q.factorial : ℝ)|
      = |Real.exp (-x) + -∑ q ∈ Finset.range k, (-x) ^ q / (q.factorial : ℝ)| := by
        rw [sub_eq_add_neg]
    _ ≤ |Real.exp (-x)| + |-∑ q ∈ Finset.range k, (-x) ^ q / (q.factorial : ℝ)| :=
        abs_add_le _ _
    _ ≤ 1 + ∑ q ∈ Finset.range k, x ^ (k - 1) := by
        rw [abs_neg]
        exact add_le_add hexp ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm))
    _ = 1 + k * x ^ (k - 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ((k : ℝ) + 1) * x ^ (k - 1) := by nlinarith

lemma integrable_rpow_mul_taylorRem (k : ℕ) (hk : 0 < k) (σ : ℝ) (hσ1 : (k : ℝ) - 1 < σ)
    (hσ2 : σ < k) :
    Integrable (fun x => x ^ (-1 - σ) * taylorRem k x) heatMeasure := by
  have hmeas : AEStronglyMeasurable (fun x => x ^ (-1 - σ) * taylorRem k x) heatMeasure :=
    ((measurable_id.pow_const _).mul (continuous_taylorRem k).measurable).aestronglyMeasurable
  refine integrable_heatMeasure_of_rpow_bounds _ 1 one_pos hmeas
    ((k.succ : ℝ) / ((k.factorial : ℝ) * k)) ((k : ℝ) - 1 - σ) (by linarith) ?_
    ((k : ℝ) + 1) ((k : ℝ) - 2 - σ) (by linarith) ?_
  · intro x hx hx1
    show |x ^ (-1 - σ) * taylorRem k x| ≤ _
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx _)]
    calc x ^ (-1 - σ) * |taylorRem k x|
        ≤ x ^ (-1 - σ) * (((k.succ : ℝ) / ((k.factorial : ℝ) * k)) * x ^ k) :=
          mul_le_mul_of_nonneg_left (abs_taylorRem_le_of_le_one k hk x hx.le hx1)
            (Real.rpow_nonneg hx.le _)
      _ = ((k.succ : ℝ) / ((k.factorial : ℝ) * k)) * (x ^ (-1 - σ) * x ^ k) := by ring
      _ = ((k.succ : ℝ) / ((k.factorial : ℝ) * k)) * x ^ ((k : ℝ) - 1 - σ) := by
          rw [← Real.rpow_natCast x k, ← Real.rpow_add hx]
          congr 2
          ring
  · intro x hx
    have hx0 : 0 < x := one_pos.trans hx
    show |x ^ (-1 - σ) * taylorRem k x| ≤ _
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
    calc x ^ (-1 - σ) * |taylorRem k x| ≤ x ^ (-1 - σ) * (((k : ℝ) + 1) * x ^ (k - 1)) :=
          mul_le_mul_of_nonneg_left (abs_taylorRem_le_of_one_le k x hx.le)
            (Real.rpow_nonneg hx0.le _)
      _ = ((k : ℝ) + 1) * (x ^ (-1 - σ) * x ^ (k - 1)) := by ring
      _ = ((k : ℝ) + 1) * x ^ ((k : ℝ) - 2 - σ) := by
          rw [← Real.rpow_natCast x (k - 1), ← Real.rpow_add hx0, Nat.cast_sub (by omega : 1 ≤ k)]
          congr 2
          push_cast
          ring

/-- Scaling: `∫_0^∞ t^{-1-σ} ψ_k(a t) dt = a^σ ∫_0^∞ x^{-1-σ} ψ_k(x) dx`. -/
lemma rpow_mul_taylorRem_comp (k : ℕ) (hk : 0 < k) (σ : ℝ) (hσ1 : (k : ℝ) - 1 < σ)
    (hσ2 : σ < k) (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun t => t ^ (-1 - σ) * taylorRem k (a * t)) (Ioi 0) ∧
    (∫ t in Ioi 0, t ^ (-1 - σ) * taylorRem k (a * t)) =
      a ^ σ * ∫ x in Ioi 0, x ^ (-1 - σ) * taylorRem k x := by
  have hg := integrable_rpow_mul_taylorRem k hk σ hσ1 hσ2
  have hpt : ∀ t, 0 < t → t ^ (-1 - σ) * taylorRem k (a * t) =
      a ^ (1 + σ) * ((a * t) ^ (-1 - σ) * taylorRem k (a * t)) := by
    intro t ht
    rw [Real.mul_rpow ha.le ht.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add ha,
      show 1 + σ + (-1 - σ) = 0 by ring, Real.rpow_zero, one_mul]
  have hcomp : IntegrableOn (fun t => (a * t) ^ (-1 - σ) * taylorRem k (a * t)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff (fun x => x ^ (-1 - σ) * taylorRem k x) 0 ha).mpr
      (by rw [mul_zero]; exact hg)
  constructor
  · exact IntegrableOn.congr_fun (Integrable.const_mul hcomp (a ^ (1 + σ)))
      (fun t ht => (hpt t ht).symm) measurableSet_Ioi
  · rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => hpt t ht), integral_const_mul,
      integral_comp_mul_left_Ioi (fun x => x ^ (-1 - σ) * taylorRem k x) 0 ha, mul_zero,
      smul_eq_mul, Real.rpow_add ha, Real.rpow_one]
    have h : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
    linear_combination (a ^ σ * ∫ x in Ioi 0, x ^ (-1 - σ) * taylorRem k x) * h

/-- The core of Lemma 3.3. If `∑ w_j = -1`, `∑ w_j a_j^q = 0` for `0 < q < k`, and
`k - 1 < σ < k`, then `∫_0^∞ t^{-1-σ} (1 + ∑ w_j e^{-a_j t}) dt = C_{k,σ} ∑ w_j a_j^σ`. -/
theorem integral_rpow_mul_one_add_sum_exp {ι : Type*} (s : Finset ι) (w a : ι → ℝ)
    (ha : ∀ j ∈ s, 0 < a j) (k : ℕ) (hk : 0 < k) (hsum : ∑ j ∈ s, w j = -1)
    (hmom : ∀ q, 0 < q → q < k → ∑ j ∈ s, w j * a j ^ q = 0)
    (σ : ℝ) (hσ1 : (k : ℝ) - 1 < σ) (hσ2 : σ < k) :
    IntegrableOn (fun t => t ^ (-1 - σ) * (1 + ∑ j ∈ s, w j * Real.exp (-t * a j))) (Ioi 0) ∧
    (∫ t in Ioi 0, t ^ (-1 - σ) * (1 + ∑ j ∈ s, w j * Real.exp (-t * a j))) =
      (∫ x in Ioi 0, x ^ (-1 - σ) * taylorRem k x) * ∑ j ∈ s, w j * a j ^ σ := by
  have hkey : ∀ t, 1 + ∑ j ∈ s, w j * Real.exp (-t * a j) =
      ∑ j ∈ s, w j * taylorRem k (a j * t) := by
    intro t
    have h := sum_mul_taylor_eq s w a k hk hsum hmom (-t)
    unfold taylorRem
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    have e : ∀ j, -(a j * t) = -t * a j := fun j => by ring
    simp_rw [e]
    rw [h]
    ring
  have hint : ∀ j ∈ s, IntegrableOn (fun t => t ^ (-1 - σ) * taylorRem k (a j * t)) (Ioi 0) :=
    fun j hj => (rpow_mul_taylorRem_comp k hk σ hσ1 hσ2 (a j) (ha j hj)).1
  have hfun : EqOn (fun t => t ^ (-1 - σ) * (1 + ∑ j ∈ s, w j * Real.exp (-t * a j)))
      (fun t => ∑ j ∈ s, w j * (t ^ (-1 - σ) * taylorRem k (a j * t))) (Ioi 0) := by
    intro t _
    beta_reduce
    rw [hkey t, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hsumint : IntegrableOn
      (fun t => ∑ j ∈ s, w j * (t ^ (-1 - σ) * taylorRem k (a j * t))) (Ioi 0) :=
    integrable_finset_sum _ fun j hj => Integrable.const_mul (hint j hj) (w j)
  refine ⟨hsumint.congr_fun hfun.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hfun,
    integral_finset_sum _ fun j hj => Integrable.const_mul (hint j hj) (w j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [integral_const_mul, (rpow_mul_taylorRem_comp k hk σ hσ1 hσ2 (a j) (ha j hj)).2]
  ring

/-- **Lemma 3.3 (vanishing heat moments).** If the even moments `∑_j c_j b_j^{2q}`
vanish for `0 < q ≤ m` and the odd moment `∑_j c_j b_j^{2m+1}` vanishes, then
`∫_0^∞ t^{-1-(m+1/2)} B_M(t) dt = 0`, an absolutely convergent integral. -/
theorem Regulator.integral_heatB_rpow (R : Regulator) (M : ℝ) (hM : 0 < M) (m : ℕ)
    (hmomE : ∀ q, 0 < q → q ≤ m → ∑ j, R.weight j * R.scale j ^ (2 * q) = 0)
    (hmomO : ∑ j, R.weight j * R.scale j ^ (2 * m + 1) = 0) :
    IntegrableOn (fun t => t ^ (-1 - ((m : ℝ) + 1 / 2)) * R.heatB M t) (Ioi 0) ∧
    (∫ t in Ioi 0, t ^ (-1 - ((m : ℝ) + 1 / 2)) * R.heatB M t) = 0 := by
  have hmom' : ∀ q, 0 < q → q < m + 1 →
      ∑ j, R.weight j * ((R.scale j * M) ^ 2) ^ q = 0 := by
    intro q hq0 hq
    calc ∑ j, R.weight j * ((R.scale j * M) ^ 2) ^ q
        = (∑ j, R.weight j * R.scale j ^ (2 * q)) * M ^ (2 * q) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = 0 := by rw [hmomE q hq0 (by omega), zero_mul]
  have hpow : ∀ j, ((R.scale j * M) ^ 2) ^ ((m : ℝ) + 1 / 2) =
      (R.scale j * M) ^ (2 * m + 1) := by
    intro j
    have hx : 0 ≤ R.scale j * M := (mul_pos (R.scale_pos j) hM).le
    rw [← Real.rpow_two, ← Real.rpow_mul hx, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have hz : ∑ j, R.weight j * ((R.scale j * M) ^ 2) ^ ((m : ℝ) + 1 / 2) = 0 := by
    simp_rw [hpow]
    calc ∑ j, R.weight j * (R.scale j * M) ^ (2 * m + 1)
        = (∑ j, R.weight j * R.scale j ^ (2 * m + 1)) * M ^ (2 * m + 1) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = 0 := by rw [hmomO, zero_mul]
  have hcore := integral_rpow_mul_one_add_sum_exp Finset.univ R.weight
    (fun j => (R.scale j * M) ^ 2) (fun j _ => pow_pos (mul_pos (R.scale_pos j) hM) 2)
    (m + 1) (Nat.succ_pos m) R.weight_sum hmom' ((m : ℝ) + 1 / 2)
    (by push_cast; linarith) (by push_cast; linarith)
  refine ⟨hcore.1, ?_⟩
  have h2 := hcore.2
  beta_reduce at h2
  rw [hz, mul_zero] at h2
  exact h2

lemma Regulator.tendsto_heatB (R : Regulator) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun M => R.heatB M t) atTop (𝓝 1) := by
  have h : ∀ j ∈ (Finset.univ : Finset (Fin R.count)), Tendsto
      (fun M : ℝ => R.weight j * Real.exp (-t * (R.scale j * M) ^ 2)) atTop (𝓝 0) := by
    intro j _
    have h2 : Tendsto (fun M : ℝ => (R.scale j * M) ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp (tendsto_id.const_mul_atTop (R.scale_pos j))
    have h1 : Tendsto (fun M : ℝ => -t * (R.scale j * M) ^ 2) atTop atBot :=
      h2.const_mul_atTop_of_neg (neg_neg_of_pos ht)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (R.weight j)
  have hs := (tendsto_finset_sum Finset.univ h).const_add 1
  simpa [Regulator.heatB] using hs

/-! ## The modulus formula and its limit -/

/-- Equation (3.29): with `K = ∑_{m ≤ r} a_m t^{-(m+1/2)} + Q`, the singular heat terms
drop out, and `∑_λ log|g_M(λ)| = -(1/2) ∫ B_M(t) Q(t) dt/t`. The regulator has `P` vanishing
even moments and `r + 1` vanishing odd moments, `r < P`, and `0 < s < 2P`. -/
theorem Regulator.hasSum_logModulus_of_weyl (R : Regulator) (P : ℕ) (hP : 0 < P)
    (hmomE : ∀ q, 0 < q → q < P → ∑ j, R.weight j * R.scale j ^ (2 * q) = 0)
    (r : ℕ) (hrP : r < P) (hmomO : ∀ m ≤ r, ∑ j, R.weight j * R.scale j ^ (2 * m + 1) = 0)
    (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0) (s : ℝ) (hs : 0 < s) (hsP : s < 2 * (P : ℝ))
    (hW : Summable fun k => (|ev k| ^ s)⁻¹) (coef : ℕ → ℝ)
    (hQ : Integrable (fun t => t⁻¹ * (heatK ev t - heatS coef r t)) heatMeasure)
    (M : ℝ) (hM : 0 < M) :
    HasSum (fun k => R.logModulus M (ev k))
      (-(1 / 2) * ∫ t, R.heatB M t * (t⁻¹ * (heatK ev t - heatS coef r t)) ∂heatMeasure) := by
  have hsum := summable_exp_of_weyl ev h0 s hs hW
  have h := R.hasSum_logModulus ev h0 hsum M (R.modulus_integrable_of_weyl P hP hmomE ev h0
    s hs hsP hW M)
  have hmom_m : ∀ m ∈ Finset.range (r + 1),
      (∀ q, 0 < q → q ≤ m → ∑ j, R.weight j * R.scale j ^ (2 * q) = 0) := by
    intro m hm q hq0 hq
    exact hmomE q hq0 (by have := Finset.mem_range.mp hm; omega)
  have hmomO' : ∀ m ∈ Finset.range (r + 1),
      ∑ j, R.weight j * R.scale j ^ (2 * m + 1) = 0 :=
    fun m hm => hmomO m (by have := Finset.mem_range.mp hm; omega)
  have hpt : ∀ t, 0 < t → R.heatB M t * (t⁻¹ * heatK ev t) =
      R.heatB M t * (t⁻¹ * (heatK ev t - heatS coef r t)) +
        ∑ m ∈ Finset.range (r + 1), coef m * (t ^ (-1 - ((m : ℝ) + 1 / 2)) * R.heatB M t) := by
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
    rw [← hS]
    ring
  have hbd : ∀ᵐ t ∂heatMeasure, ‖R.heatB M t‖ ≤ 1 + ∑ j, |R.weight j| := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs]
    exact R.abs_heatB_le M t (le_of_lt ht)
  have hQint : Integrable (fun t => R.heatB M t * (t⁻¹ * (heatK ev t - heatS coef r t)))
      heatMeasure :=
    hQ.bdd_mul' (R.measurable_heatB M).aestronglyMeasurable hbd
  have hmoments : ∀ m ∈ Finset.range (r + 1), Integrable
      (fun t => coef m * (t ^ (-1 - ((m : ℝ) + 1 / 2)) * R.heatB M t)) heatMeasure :=
    fun m hm => Integrable.const_mul (R.integral_heatB_rpow M hM m (hmom_m m hm) (hmomO' m hm)).1
      (coef m)
  have hval : (∫ t, R.heatB M t * (t⁻¹ * heatK ev t) ∂heatMeasure) =
      ∫ t, R.heatB M t * (t⁻¹ * (heatK ev t - heatS coef r t)) ∂heatMeasure := by
    calc (∫ t, R.heatB M t * (t⁻¹ * heatK ev t) ∂heatMeasure)
        = ∫ t, (R.heatB M t * (t⁻¹ * (heatK ev t - heatS coef r t)) +
            ∑ m ∈ Finset.range (r + 1), coef m * (t ^ (-1 - ((m : ℝ) + 1 / 2)) *
              R.heatB M t)) ∂heatMeasure := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact hpt t ht
      _ = (∫ t, R.heatB M t * (t⁻¹ * (heatK ev t - heatS coef r t)) ∂heatMeasure) +
            ∑ m ∈ Finset.range (r + 1), ∫ t, coef m * (t ^ (-1 - ((m : ℝ) + 1 / 2)) *
              R.heatB M t) ∂heatMeasure := by
          rw [integral_add hQint (integrable_finset_sum _ hmoments),
            integral_finset_sum _ hmoments]
      _ = ∫ t, R.heatB M t * (t⁻¹ * (heatK ev t - heatS coef r t)) ∂heatMeasure := by
          rw [Finset.sum_eq_zero fun m hm => by
            rw [integral_const_mul, (R.integral_heatB_rpow M hM m (hmom_m m hm)
              (hmomO' m hm)).2, mul_zero], add_zero]
  have hmk : (fun t => R.modKernel M t * heatK ev t) =
      fun t => -(R.heatB M t * (t⁻¹ * heatK ev t)) := by
    funext t
    unfold Regulator.modKernel
    ring
  rw [hmk, integral_neg, hval] at h
  convert h using 1
  ring

/-- **The modulus limit (3.30).** `∑_λ log|g_M(λ)| → -(1/2) ∫_0^∞ Q(t) dt/t`. -/
theorem Regulator.tendsto_logModulus (R : Regulator) (P : ℕ) (hP : 0 < P)
    (hmomE : ∀ q, 0 < q → q < P → ∑ j, R.weight j * R.scale j ^ (2 * q) = 0)
    (r : ℕ) (hrP : r < P) (hmomO : ∀ m ≤ r, ∑ j, R.weight j * R.scale j ^ (2 * m + 1) = 0)
    (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0) (s : ℝ) (hs : 0 < s) (hsP : s < 2 * (P : ℝ))
    (hW : Summable fun k => (|ev k| ^ s)⁻¹) (coef : ℕ → ℝ)
    (hQ : Integrable (fun t => t⁻¹ * (heatK ev t - heatS coef r t)) heatMeasure) :
    Tendsto (fun M : ℝ => ∑' k, R.logModulus M (ev k)) atTop
      (𝓝 (-(1 / 2) * ∫ t, t⁻¹ * (heatK ev t - heatS coef r t) ∂heatMeasure)) := by
  have hlim : Tendsto (fun M : ℝ =>
      ∫ t, R.heatB M t * (t⁻¹ * (heatK ev t - heatS coef r t)) ∂heatMeasure) atTop
      (𝓝 (∫ t, t⁻¹ * (heatK ev t - heatS coef r t) ∂heatMeasure)) :=
    tendsto_integral_filter_of_dominated_convergence
      (fun t => (1 + ∑ j, |R.weight j|) * |t⁻¹ * (heatK ev t - heatS coef r t)|)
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
          (R.tendsto_heatB t ht).mul_const (t⁻¹ * (heatK ev t - heatS coef r t)))
  refine (hlim.const_mul (-(1 / 2))).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  exact (R.hasSum_logModulus_of_weyl P hP hmomE r hrP hmomO ev h0 s hs hsP hW coef hQ M
    hM).tsum_eq.symm

/-! ## The unnormalized product -/

lemma norm_one_add_mul_I (q : ℝ) :
    ‖(1 : ℂ) + (q : ℂ) * Complex.I‖ = Real.sqrt (1 + q ^ 2) := by
  simp [Complex.norm_def, Complex.normSq_apply, pow_two]

lemma arg_one_add_mul_I (q : ℝ) : Complex.arg (1 + (q : ℂ) * Complex.I) = Real.arctan q := by
  simp [Complex.arg, norm_one_add_mul_I, Real.arctan_eq_arcsin]

/-- `1 + iq = exp((1/2) log(1 + q²) + i arctan q)`. -/
lemma one_add_mul_I_eq_exp (q : ℝ) :
    (1 : ℂ) + (q : ℂ) * Complex.I =
      Complex.exp (((Real.log (1 + q ^ 2) / 2 : ℝ) : ℂ) + ((Real.arctan q : ℝ) : ℂ) * Complex.I) := by
  have hz : (1 : ℂ) + (q : ℂ) * Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have hlog : Complex.log ((1 : ℂ) + (q : ℂ) * Complex.I) =
      ((Real.log (1 + q ^ 2) / 2 : ℝ) : ℂ) + ((Real.arctan q : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · rw [Complex.log_re, norm_one_add_mul_I, Real.log_sqrt (by positivity : (0 : ℝ) ≤ 1 + q ^ 2)]
      simp
    · rw [Complex.log_im, arg_one_add_mul_I]
      simp
  rw [← hlog, Complex.exp_log hz]

/-- `g_M(x) = exp(log|g_M(x)| + iθ_M(x))`, so the logarithm (3.10) is `log|g_M| + iθ_M`. -/
theorem Regulator.groupedFactor_eq_exp (R : Regulator) (c : Fin R.count → ℤ)
    (hc : ∀ j, R.weight j = (c j : ℝ)) (M x : ℝ) :
    groupedFactor R c M x =
      Complex.exp ((R.logModulus M x : ℂ) + (R.angle M x : ℂ) * Complex.I) := by
  unfold groupedFactor Regulator.logModulus Regulator.angle
  simp_rw [one_add_mul_I_eq_exp, ← Complex.exp_int_mul]
  rw [← Complex.exp_sum]
  congr 1
  simp_rw [hc]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The unnormalized product `Z_M = ∏_λ g_M(λ)` converges, with value `exp(L_M + iΘ_M)`. -/
theorem Regulator.hasProd_groupedFactor (R : Regulator) (c : Fin R.count → ℤ)
    (hc : ∀ j, R.weight j = (c j : ℝ)) (ev : ℕ → ℝ) (hsp : SpectralHypotheses ev R.kernel)
    (M : ℝ) (hM : 0 < M) (L : ℝ) (hL : HasSum (fun k => R.logModulus M (ev k)) L) :
    HasProd (fun k => groupedFactor R c M (ev k))
      (Complex.exp ((L : ℂ) + (R.phaseLift ev M : ℂ) * Complex.I)) := by
  have ha : HasSum (fun k => R.angle M (ev k)) (R.phaseLift ev M) :=
    (R.hasSum_angle ev hsp M hM).summable.hasSum
  have h : HasSum (fun k => (R.logModulus M (ev k) : ℂ) + (R.angle M (ev k) : ℂ) * Complex.I)
      ((L : ℂ) + (R.phaseLift ev M : ℂ) * Complex.I) :=
    (Complex.hasSum_ofReal.mpr hL).add ((Complex.hasSum_ofReal.mpr ha).mul_right Complex.I)
  have hfun : (fun k => groupedFactor R c M (ev k)) = fun k =>
      Complex.exp ((R.logModulus M (ev k) : ℂ) + (R.angle M (ev k) : ℂ) * Complex.I) :=
    funext fun k => R.groupedFactor_eq_exp c hc M (ev k)
  rw [hfun]
  exact h.cexp

/-- **Theorem 3.1, equation (3.5).** The unnormalized PV product converges to
`𝒩 exp(-iπη/2)` with `𝒩 = exp(-(1/2) ∫_0^∞ Q(t) dt/t)`, equation (3.3). -/
theorem Regulator.tendsto_product (R : Regulator) (c : Fin R.count → ℤ)
    (hc : ∀ j, R.weight j = (c j : ℝ)) (ev : ℕ → ℝ) (hsp : SpectralHypotheses ev R.kernel)
    (P : ℕ) (hP : 0 < P)
    (hmomE : ∀ q, 0 < q → q < P → ∑ j, R.weight j * R.scale j ^ (2 * q) = 0)
    (r : ℕ) (hrP : r < P) (hmomO : ∀ m ≤ r, ∑ j, R.weight j * R.scale j ^ (2 * m + 1) = 0)
    (s : ℝ) (hs : 0 < s) (hsP : s < 2 * (P : ℝ))
    (hW : Summable fun k => (|ev k| ^ s)⁻¹) (coef : ℕ → ℝ)
    (hQ : Integrable (fun t => t⁻¹ * (heatK ev t - heatS coef r t)) heatMeasure) :
    Tendsto (fun M : ℝ => ∏' k, groupedFactor R c M (ev k)) atTop
      (𝓝 (((Real.exp (-(1 / 2) * ∫ t, t⁻¹ * (heatK ev t - heatS coef r t) ∂heatMeasure) : ℝ) : ℂ) *
        unitPhase (-(Real.pi / 2) * etaHeat ev))) := by
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ,
      L = -(1 / 2) * ∫ t, t⁻¹ * (heatK ev t - heatS coef r t) ∂heatMeasure := ⟨_, rfl⟩
  have hL := R.tendsto_logModulus P hP hmomE r hrP hmomO ev hsp.nonzero s hs hsP hW coef hQ
  rw [← hLdef] at hL ⊢
  have hΘ := R.tendsto_phaseLift ev hsp
  have hcont : Continuous fun p : ℝ × ℝ => Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
    fun_prop
  have h := (hcont.tendsto (L, -(Real.pi / 2) * etaHeat ev)).comp (hL.prodMk_nhds hΘ)
  have hval : Complex.exp ((L : ℂ) + ((-(Real.pi / 2) * etaHeat ev : ℝ) : ℂ) * Complex.I) =
      ((Real.exp L : ℝ) : ℂ) * unitPhase (-(Real.pi / 2) * etaHeat ev) := by
    rw [Complex.exp_add, Complex.ofReal_exp]
    rfl
  rw [← hval]
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  have hsumL : HasSum (fun k => R.logModulus M (ev k)) (∑' k, R.logModulus M (ev k)) :=
    (R.hasSum_logModulus_of_weyl P hP hmomE r hrP hmomO ev hsp.nonzero s hs hsP hW coef hQ M
      hM).summable.hasSum
  exact ((R.hasProd_groupedFactor c hc ev hsp M hM _ hsumL).tprod_eq).symm

/-- Equation (3.30): `|Z_M| → 𝒩`. -/
theorem Regulator.tendsto_norm_product (R : Regulator) (c : Fin R.count → ℤ)
    (hc : ∀ j, R.weight j = (c j : ℝ)) (ev : ℕ → ℝ) (hsp : SpectralHypotheses ev R.kernel)
    (P : ℕ) (hP : 0 < P)
    (hmomE : ∀ q, 0 < q → q < P → ∑ j, R.weight j * R.scale j ^ (2 * q) = 0)
    (r : ℕ) (hrP : r < P) (hmomO : ∀ m ≤ r, ∑ j, R.weight j * R.scale j ^ (2 * m + 1) = 0)
    (s : ℝ) (hs : 0 < s) (hsP : s < 2 * (P : ℝ))
    (hW : Summable fun k => (|ev k| ^ s)⁻¹) (coef : ℕ → ℝ)
    (hQ : Integrable (fun t => t⁻¹ * (heatK ev t - heatS coef r t)) heatMeasure) :
    Tendsto (fun M : ℝ => ‖∏' k, groupedFactor R c M (ev k)‖) atTop
      (𝓝 (Real.exp (-(1 / 2) * ∫ t, t⁻¹ * (heatK ev t - heatS coef r t) ∂heatMeasure))) := by
  have h := (R.tendsto_product c hc ev hsp P hP hmomE r hrP hmomO s hs hsP hW coef hQ).norm
  unfold unitPhase at h
  rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_exp_ofReal_mul_I, mul_one] at h

/-! ## The binomial regulators -/

/-- `∑_{j=1}^N c_j j^k = 0` for `0 < k < N`. -/
theorem binomialRegulator_moment (N : ℕ) (hN : 0 < N) (k : ℕ) (hk0 : 0 < k) (hk : k < N) :
    ∑ j, (binomialRegulator N hN).weight j * (binomialRegulator N hN).scale j ^ k = 0 := by
  have h := altMoment_eq_zero N k hk
  unfold altMoment at h
  rw [Finset.sum_range_succ'] at h
  simp only [Nat.cast_zero, zero_pow (show k ≠ 0 by omega), mul_zero, add_zero] at h
  have h' : ((∑ i ∈ Finset.range N, (-1 : ℤ) ^ (i + 1) * ((N.choose (i + 1) : ℕ) : ℤ) *
      ((i + 1 : ℕ) : ℤ) ^ k : ℤ) : ℝ) = 0 := by
    rw [h, Int.cast_zero]
  push_cast at h'
  dsimp only [binomialRegulator]
  rw [show (∑ j : Fin N, ((coefficient N (j.val + 1) : ℤ) : ℝ) * ((j.val : ℝ) + 1) ^ k) =
      ∑ j ∈ Finset.range N, ((coefficient N (j + 1) : ℤ) : ℝ) * ((j : ℝ) + 1) ^ k from
    Fin.sum_univ_eq_sum_range
      (fun j => ((coefficient N (j + 1) : ℤ) : ℝ) * ((j : ℝ) + 1) ^ k) N]
  simp only [coefficient]
  push_cast
  exact h'

/-- **Theorem 3.1** for the binomial regulator of order `N = 2n` and an operator in odd
dimension `2r + 1 < N`: if `∑|λ_k|^{-s} < ∞` with `0 < s < N`, `|T(t)| ≤ C t^α` on `(0, 1]`
with `α > -1/2`, and `K(t) - ∑_{m ≤ r} a_m t^{-(m+1/2)} = Q(t)` with `Q(t)/t` integrable,
then `Z_M → exp(-(1/2) ∫ Q(t) dt/t) exp(-iπ η/2)`. -/
theorem binomialRegulator_tendsto_product (n r : ℕ) (hrn : r < n)
    (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0) (s : ℝ) (hs : 0 < s) (hsn : s < 2 * (n : ℝ))
    (hW : Summable fun k => (|ev k| ^ s)⁻¹) (C α : ℝ) (hα : -(1 / 2) < α)
    (hBF : ∀ t, 0 < t → t ≤ 1 → |heatTrace ev t| ≤ C * t ^ α) (coef : ℕ → ℝ)
    (hQ : Integrable (fun t => t⁻¹ * (heatK ev t - heatS coef r t)) heatMeasure) :
    Tendsto (fun M : ℝ => ∏' k, groupedFactor (binomialRegulator (2 * n) (by omega))
        (fun j => coefficient (2 * n) (j.val + 1)) M (ev k)) atTop
      (𝓝 (((Real.exp (-(1 / 2) * ∫ t, t⁻¹ * (heatK ev t - heatS coef r t) ∂heatMeasure) : ℝ) : ℂ) *
        unitPhase (-(Real.pi / 2) * etaHeat ev))) :=
  (binomialRegulator (2 * n) (by omega)).tendsto_product
    (fun j => coefficient (2 * n) (j.val + 1)) (fun j => rfl) ev
    (binomialRegulator_spectralHypotheses_of_weyl_bf n (by omega) ev h0 s hs (by linarith) hW
      C α hα hBF)
    n (by omega)
    (fun q hq0 hq => binomialRegulator_moment (2 * n) (by omega) (2 * q) (by omega) (by omega))
    r hrn
    (fun m hm => binomialRegulator_moment (2 * n) (by omega) (2 * m + 1) (by omega) (by omega))
    s hs hsn hW coef hQ

end PVEta
