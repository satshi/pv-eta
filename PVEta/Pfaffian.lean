import PVEta.Modulus

/-!
# Pfaffians (Section 4, Theorem 4.1)

**Finite-dimensional part.** On a complex inner product space, an antiunitary `J` with
`J² = -1` defines the complex bilinear skew form `ω(u, v) = ⟨Ju, v⟩`, and
`A_m(u, v) = ω(u, (D + im)v)`, equation (4.2), is skew for `D` symmetric with `JD = DJ`,
by (4.5). On an eigenspace of `D` with eigenvalue `λ`, `Pf(A_m) = (λ + im)^d Pf(ω)`, (4.6);
in the PV combination with `∑ c_j = 0` the Pfaffian of `ω` cancels and the eigenspace
contributes `g_M(λ)^d`. On an orthonormal list `e₁, Je₁, …, e_d, Je_d`, `Pf(ω) = 1`.

**Spectral part.** Listing each `J`-pair of eigenvalues once, `P_M = ∏_k g_M(λ_k)` is the
regularized Pfaffian (4.7). Its square is the determinant `Z_M` of the full spectrum, in
which every eigenvalue appears twice, (4.3), and `P_M → 𝒩^{1/2} exp(-iπη/4)`, (4.4).

Not formalized: the decomposition of the Hilbert space into eigenspaces of `D` and the
existence of an orthonormal basis of the form `e₁, Je₁, …` in each eigenspace.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology BigOperators InnerProductSpace
namespace PVEta

/-! ## Pfaffians -/

/-- The Pfaffian of `(A(v_a, v_b))_{a,b}` for an ordered list `v`, by expansion along the
first entry. -/
def pfaffian {ι R : Type*} [CommRing R] (A : ι → ι → R) : List ι → R
  | [] => 1
  | i :: rest => ∑ k : Fin rest.length,
      (-1) ^ (k : ℕ) * A i (rest.get k) * pfaffian A (rest.eraseIdx k)
termination_by l => l.length
decreasing_by
  have h := List.length_eraseIdx_add_one k.isLt
  simp only [List.length_cons]
  omega

/-- Homogeneity: if `B = c A` on the list, then `Pf(B) = c^{n/2} Pf(A)` for a list of
length `n`. -/
theorem pfaffian_congr_smul {ι R : Type*} [CommRing R] (A B : ι → ι → R) (c : R) :
    ∀ l : List ι, (∀ u ∈ l, ∀ v ∈ l, B u v = c * A u v) →
      pfaffian B l = c ^ (l.length / 2) * pfaffian A l
  | [], _ => by simp [pfaffian]
  | i :: rest, h => by
    rw [pfaffian, pfaffian, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := List.length_eraseIdx_add_one k.isLt
    have hsub : ∀ u ∈ rest.eraseIdx k, ∀ v ∈ rest.eraseIdx k, B u v = c * A u v :=
      fun u hu v hv => h u (List.mem_cons.mpr (Or.inr (List.eraseIdx_subset hu)))
        v (List.mem_cons.mpr (Or.inr (List.eraseIdx_subset hv)))
    have hi : i ∈ i :: rest := List.mem_cons.mpr (Or.inl rfl)
    have hr : rest.get k ∈ i :: rest := by simp
    rw [pfaffian_congr_smul A B c (rest.eraseIdx k) hsub, h i hi (rest.get k) hr]
    have hexp : (i :: rest).length / 2 = (rest.eraseIdx k).length / 2 + 1 := by
      simp only [List.length_cons]
      omega
    rw [hexp, pow_succ]
    ring
termination_by l _ => l.length
decreasing_by
  simp only [List.length_cons]
  omega

/-! ## The skew form of an antiunitary `J` with `J² = -1` -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- An antiunitary operator `J` with `J² = -1`, condition (4.1). -/
structure Quaternionic (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  J : E → E
  map_add : ∀ u v, J (u + v) = J u + J v
  map_smul : ∀ (c : ℂ) u, J (c • u) = (starRingEnd ℂ c) • J u
  inner_map_map : ∀ u v, ⟪J u, J v⟫_ℂ = ⟪v, u⟫_ℂ
  map_map : ∀ u, J (J u) = -u

namespace Quaternionic

variable (Q : Quaternionic E)

/-- `ω(u, v) = ⟨Ju, v⟩`, equation (4.2). -/
def omega (u v : E) : ℂ := ⟪Q.J u, v⟫_ℂ

lemma omega_add_left (u u' v : E) : Q.omega (u + u') v = Q.omega u v + Q.omega u' v := by
  simp only [omega, Q.map_add, inner_add_left]

lemma omega_smul_left (c : ℂ) (u v : E) : Q.omega (c • u) v = c * Q.omega u v := by
  simp [omega, Q.map_smul, inner_smul_left]

lemma omega_add_right (u v v' : E) : Q.omega u (v + v') = Q.omega u v + Q.omega u v' := by
  simp only [omega, inner_add_right]

lemma omega_smul_right (c : ℂ) (u v : E) : Q.omega u (c • v) = c * Q.omega u v := by
  simp only [omega, inner_smul_right]

/-- `ω` is skew-symmetric. -/
lemma omega_swap (u v : E) : Q.omega v u = -Q.omega u v := by
  unfold omega
  have h := Q.inner_map_map v (Q.J u)
  rw [Q.map_map, inner_neg_right] at h
  rw [← h, neg_neg]

/-- For `D` symmetric with `JD = DJ`, `ω(Du, v) = ω(u, Dv)`, equation (4.5). -/
lemma omega_D (D : E → E) (hD : ∀ u v, ⟪D u, v⟫_ℂ = ⟪u, D v⟫_ℂ)
    (hJD : ∀ u, Q.J (D u) = D (Q.J u)) (u v : E) :
    Q.omega (D u) v = Q.omega u (D v) := by
  simp only [omega, hJD, hD]

/-- `A_m(u, v) = ω(u, (D + im)v)`, equation (4.2). -/
def formA (D : E → E) (m : ℝ) (u v : E) : ℂ := Q.omega u (D v + (Complex.I * m) • v)

/-- `A_m` is skew-symmetric. -/
lemma formA_swap (D : E → E) (hD : ∀ u v, ⟪D u, v⟫_ℂ = ⟪u, D v⟫_ℂ)
    (hJD : ∀ u, Q.J (D u) = D (Q.J u)) (m : ℝ) (u v : E) :
    Q.formA D m v u = -Q.formA D m u v := by
  unfold formA
  simp only [Q.omega_add_right, Q.omega_smul_right]
  rw [← Q.omega_D D hD hJD v u, Q.omega_swap u (D v), Q.omega_swap u v]
  ring

/-- `J` preserves the eigenspaces of `D` for real eigenvalues. -/
lemma map_eigen (D : E → E) (hJD : ∀ u, Q.J (D u) = D (Q.J u)) (μ : ℝ) (v : E)
    (hv : D v = (μ : ℂ) • v) : D (Q.J v) = (μ : ℂ) • Q.J v := by
  rw [← hJD, hv, Q.map_smul, Complex.conj_ofReal]

/-- **Equation (4.6).** On a list of eigenvectors of `D` for `μ`, of length `n`,
`Pf(A_m) = (μ + im)^{n/2} Pf(ω)`. -/
theorem pfaffian_formA (D : E → E) (μ m : ℝ) (l : List E)
    (hl : ∀ v ∈ l, D v = (μ : ℂ) • v) :
    pfaffian (Q.formA D m) l = ((μ : ℂ) + Complex.I * m) ^ (l.length / 2) *
      pfaffian Q.omega l := by
  apply pfaffian_congr_smul
  intro u _ v hv
  unfold formA
  rw [hl v hv, ← add_smul, Q.omega_smul_right]

/-- **The PV ratio of Pfaffians on one eigenspace.** On a list `l` of eigenvectors for
`μ ≠ 0` with `Pf(ω) ≠ 0`, the combination of `Pf(A_m)` with masses `0` and `b_j M` and
exponents `1` and `c_j` is `g_M(μ)^{n/2}`; the factor `Pf(ω)` cancels since `∑ c_j = 0`. -/
theorem pfaffian_ratio (R : Regulator) (c : Fin R.count → ℤ)
    (hc : ∀ j, R.weight j = (c j : ℝ)) (D : E → E) (μ M : ℝ) (hμ : μ ≠ 0) (l : List E)
    (hl : ∀ v ∈ l, D v = (μ : ℂ) • v) (hpf : pfaffian Q.omega l ≠ 0) :
    pfaffian (Q.formA D 0) l * ∏ j, pfaffian (Q.formA D (R.scale j * M)) l ^ c j =
      groupedFactor R c M μ ^ (l.length / 2) := by
  have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
  have hsumZ : ∑ j, c j = -1 := by
    have h := R.weight_sum
    simp_rw [hc] at h
    exact_mod_cast h
  have hA0 : pfaffian (Q.formA D 0) l = (μ : ℂ) ^ (l.length / 2) * pfaffian Q.omega l := by
    rw [Q.pfaffian_formA D μ 0 l hl]
    simp only [Complex.ofReal_zero, mul_zero, add_zero]
  have hAj : ∀ j, pfaffian (Q.formA D (R.scale j * M)) l =
      ((μ : ℂ) ^ (l.length / 2) * pfaffian Q.omega l) *
        (1 + ((R.scale j * M / μ : ℝ) : ℂ) * Complex.I) ^ (l.length / 2) := by
    intro j
    have hz : (μ : ℂ) + Complex.I * ((R.scale j * M : ℝ) : ℂ) =
        (μ : ℂ) * (1 + ((R.scale j * M / μ : ℝ) : ℂ) * Complex.I) := by
      push_cast
      field_simp
      ring
    rw [Q.pfaffian_formA D μ _ l hl, hz, mul_pow]
    ring
  rw [hA0]
  simp_rw [hAj]
  set a := (μ : ℂ) ^ (l.length / 2) * pfaffian Q.omega l with ha
  have ha0 : a ≠ 0 := mul_ne_zero (pow_ne_zero _ hμc) hpf
  simp_rw [mul_zpow]
  rw [Finset.prod_mul_distrib, prod_zpow_eq_zpow_sum₀ _ _ ha0, hsumZ, zpow_neg_one,
    ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
  unfold groupedFactor
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm ((l.length / 2 : ℕ) : ℤ)]

/-- The list `e₁, Je₁, …, e_d, Je_d`. -/
def quatList (es : List E) : List E := es.flatMap fun e => [e, Q.J e]

lemma quatList_cons (e : E) (es : List E) :
    Q.quatList (e :: es) = e :: Q.J e :: Q.quatList es := by
  simp [quatList]

lemma length_quatList (es : List E) : (Q.quatList es).length = 2 * es.length := by
  induction es with
  | nil => simp [quatList]
  | cons e es ih =>
    rw [Q.quatList_cons]
    simp only [List.length_cons, ih]
    ring

/-- On an orthonormal list `e₁, Je₁, …, e_d, Je_d`, `Pf(ω) = 1`; in particular `ω` is
nondegenerate there. -/
theorem pfaffian_omega_quatList (es : List E)
    (horth : (Q.quatList es).Pairwise fun u v => ⟪u, v⟫_ℂ = 0)
    (hnorm : ∀ e ∈ es, ⟪e, e⟫_ℂ = 1) :
    pfaffian Q.omega (Q.quatList es) = 1 := by
  induction es with
  | nil => simp [quatList, pfaffian]
  | cons e es ih =>
    rw [Q.quatList_cons] at horth ⊢
    have hp := List.pairwise_cons.mp horth
    have hp2 := List.pairwise_cons.mp hp.2
    have hω0 : ∀ w ∈ Q.quatList es, Q.omega e w = 0 := fun w hw => hp2.1 w hw
    have hω1 : Q.omega e (Q.J e) = 1 := by
      unfold omega
      rw [Q.inner_map_map]
      exact hnorm e (List.mem_cons.mpr (Or.inl rfl))
    have hih := ih hp2.2 (fun e' he' => hnorm e' (List.mem_cons.mpr (Or.inr he')))
    rw [pfaffian, Finset.sum_eq_single (⟨0, by simp⟩ : Fin (Q.J e :: Q.quatList es).length)]
    · simp [hω1, hih]
    · intro b _ hb
      obtain ⟨b, hb'⟩ := b
      cases b with
      | zero => exact absurd rfl hb
      | succ k =>
        have hmem : (Q.J e :: Q.quatList es).get ⟨k + 1, hb'⟩ ∈ Q.quatList es := by simp
        rw [hω0 _ hmem, mul_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- **The eigenspace contribution.** On an orthonormal list `e₁, Je₁, …, e_d, Je_d` of
eigenvectors for `μ ≠ 0`, the PV combination of Pfaffians is `g_M(μ)^d`. -/
theorem pfaffian_ratio_quatList (R : Regulator) (c : Fin R.count → ℤ)
    (hc : ∀ j, R.weight j = (c j : ℝ)) (D : E → E) (hJD : ∀ u, Q.J (D u) = D (Q.J u))
    (μ M : ℝ) (hμ : μ ≠ 0) (es : List E) (hes : ∀ e ∈ es, D e = (μ : ℂ) • e)
    (horth : (Q.quatList es).Pairwise fun u v => ⟪u, v⟫_ℂ = 0)
    (hnorm : ∀ e ∈ es, ⟪e, e⟫_ℂ = 1) :
    pfaffian (Q.formA D 0) (Q.quatList es) *
        ∏ j, pfaffian (Q.formA D (R.scale j * M)) (Q.quatList es) ^ c j =
      groupedFactor R c M μ ^ es.length := by
  have hl : ∀ v ∈ Q.quatList es, D v = (μ : ℂ) • v := by
    intro v hv
    simp only [quatList, List.mem_flatMap, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at hv
    obtain ⟨e, he, rfl | rfl⟩ := hv
    · exact hes _ he
    · exact Q.map_eigen D hJD μ e (hes e he)
  have hpf : pfaffian Q.omega (Q.quatList es) ≠ 0 := by
    rw [Q.pfaffian_omega_quatList es horth hnorm]
    exact one_ne_zero
  rw [Q.pfaffian_ratio R c hc D μ M hμ _ hl hpf, Q.length_quatList]
  congr 1
  omega

end Quaternionic

/-! ## The spectral Pfaffian -/

/-- The full spectrum when each `J`-pair `λ_k, λ_k` is listed once in `ev`. -/
def pairSpectrum (ev : ℕ → ℝ) (i : ℕ) : ℝ := ev (i / 2)

lemma pairSpectrum_two_mul (ev : ℕ → ℝ) (k : ℕ) : pairSpectrum ev (2 * k) = ev k := by
  unfold pairSpectrum
  congr 1
  omega

lemma pairSpectrum_two_mul_add_one (ev : ℕ → ℝ) (k : ℕ) :
    pairSpectrum ev (2 * k + 1) = ev k := by
  unfold pairSpectrum
  congr 1
  omega

lemma hasSum_pair {f : ℝ → ℝ} {ev : ℕ → ℝ} {a : ℝ} (h : HasSum (fun k => f (ev k)) a) :
    HasSum (fun i => f (pairSpectrum ev i)) (2 * a) := by
  rw [two_mul]
  refine HasSum.even_add_odd ?_ ?_
  · simpa only [pairSpectrum_two_mul] using h
  · simpa only [pairSpectrum_two_mul_add_one] using h

lemma hasProd_pair {f : ℝ → ℂ} {ev : ℕ → ℝ} {a : ℂ} (h : HasProd (fun k => f (ev k)) a) :
    HasProd (fun i => f (pairSpectrum ev i)) (a * a) := by
  refine HasProd.even_mul_odd ?_ ?_
  · simpa only [pairSpectrum_two_mul] using h
  · simpa only [pairSpectrum_two_mul_add_one] using h

lemma summable_of_pair {g : ℝ → ℝ} {ev : ℕ → ℝ}
    (h : Summable fun i => g (pairSpectrum ev i)) : Summable fun k => g (ev k) := by
  have := h.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  simpa only [Function.comp_def, pairSpectrum_two_mul] using this

lemma heatTrace_pair (ev : ℕ → ℝ) (hsum : ∀ t, 0 < t → Summable fun k => |mode (ev k) t|)
    (t : ℝ) (ht : 0 < t) : heatTrace (pairSpectrum ev) t = 2 * heatTrace ev t :=
  (hasSum_pair (f := fun x => mode x t) (hsum t ht).of_abs.hasSum).tsum_eq

lemma heatK_pair (ev : ℕ → ℝ) (hsum : ∀ t, 0 < t → Summable fun k => Real.exp (-t * ev k ^ 2))
    (t : ℝ) (ht : 0 < t) : heatK (pairSpectrum ev) t = 2 * heatK ev t :=
  (hasSum_pair (f := fun x => Real.exp (-t * x ^ 2)) (hsum t ht).hasSum).tsum_eq

lemma etaHeat_pair (ev : ℕ → ℝ) (hsum : ∀ t, 0 < t → Summable fun k => |mode (ev k) t|) :
    etaHeat (pairSpectrum ev) = 2 * etaHeat ev := by
  unfold etaHeat
  have h : (∫ t, heatWeight t * heatTrace (pairSpectrum ev) t ∂heatMeasure) =
      ∫ t, 2 * (heatWeight t * heatTrace ev t) ∂heatMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [heatTrace_pair ev hsum t ht]
    ring
  rw [h, integral_const_mul]
  ring

lemma heatS_half (coef : ℕ → ℝ) (r : ℕ) (t : ℝ) :
    heatS (fun m => coef m / 2) r t = heatS coef r t / 2 := by
  unfold heatS
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

/-- **Theorem 4.1, spectral part, equations (4.3), (4.4), (4.7).** List each `J`-pair of
eigenvalues once in `ev`, so that the full spectrum is `pairSpectrum ev`. Assume the hypotheses of
Theorem 3.1 for the full spectrum and the binomial regulator of order `2n`. Then the
regularized Pfaffian `P_M = ∏_k g_M(λ_k)` satisfies `P_M² = Z_M` for every `M > 0`, and
`P_M → 𝒩^{1/2} exp(-iπη/4)`, where `𝒩` and `η` are those of the full spectrum. -/
theorem binomialRegulator_pfaffian (n r : ℕ) (hrn : r < n) (ev : ℕ → ℝ)
    (h0 : ∀ i, pairSpectrum ev i ≠ 0) (s : ℝ) (hs : 0 < s) (hsn : s < 2 * (n : ℝ))
    (hW : Summable fun i => (|pairSpectrum ev i| ^ s)⁻¹) (C α : ℝ) (hα : -(1 / 2) < α)
    (hBF : ∀ t, 0 < t → t ≤ 1 → |heatTrace (pairSpectrum ev) t| ≤ C * t ^ α)
    (coef : ℕ → ℝ)
    (hQ : Integrable (fun t => t⁻¹ * (heatK (pairSpectrum ev) t - heatS coef r t))
      heatMeasure) :
    (∀ M : ℝ, 0 < M →
      HasProd (fun i => groupedFactor (binomialRegulator (2 * n) (by omega))
          (fun j => coefficient (2 * n) (j.val + 1)) M (pairSpectrum ev i))
        ((∏' k, groupedFactor (binomialRegulator (2 * n) (by omega))
          (fun j => coefficient (2 * n) (j.val + 1)) M (ev k)) ^ 2)) ∧
    Tendsto (fun M : ℝ => ∏' k, groupedFactor (binomialRegulator (2 * n) (by omega))
        (fun j => coefficient (2 * n) (j.val + 1)) M (ev k)) atTop
      (𝓝 (((Real.exp (-(1 / 4) * ∫ t, t⁻¹ * (heatK (pairSpectrum ev) t - heatS coef r t)
          ∂heatMeasure) : ℝ) : ℂ) *
        unitPhase (-(Real.pi / 4) * etaHeat (pairSpectrum ev)))) := by
  have h0' : ∀ k, ev k ≠ 0 := fun k => by simpa only [pairSpectrum_two_mul] using h0 (2 * k)
  have hW' : Summable fun k => (|ev k| ^ s)⁻¹ := summable_of_pair (g := fun x => (|x| ^ s)⁻¹) hW
  have hsum := summable_abs_mode_of_weyl ev h0' s hs hW'
  have hsumK := summable_exp_of_weyl ev h0' s hs hW'
  have hBF' : ∀ t, 0 < t → t ≤ 1 → |heatTrace ev t| ≤ C / 2 * t ^ α := by
    intro t ht ht1
    have h := hBF t ht ht1
    rw [heatTrace_pair ev hsum t ht, abs_mul, abs_two] at h
    linarith
  have hQ' : Integrable (fun t => t⁻¹ * (heatK ev t - heatS (fun m => coef m / 2) r t))
      heatMeasure := by
    refine (hQ.const_mul (1 / 2)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [heatK_pair ev hsumK t ht, heatS_half]
    ring
  have hsp := binomialRegulator_spectralHypotheses_of_weyl_bf n (by omega) ev h0' s hs
    (by linarith) hW' (C / 2) α hα hBF'
  constructor
  · intro M hM
    have hL := (binomialRegulator (2 * n) (by omega)).hasSum_logModulus ev h0' hsumK M
      ((binomialRegulator (2 * n) (by omega)).modulus_integrable_of_weyl n (by omega)
        (fun q hq0 hq => binomialRegulator_moment (2 * n) (by omega) (2 * q) (by omega)
          (by omega)) ev h0' s hs hsn hW' M)
    have hp := (binomialRegulator (2 * n) (by omega)).hasProd_groupedFactor
      (fun j => coefficient (2 * n) (j.val + 1)) (fun j => rfl) ev hsp M hM _ hL
    rw [hp.tprod_eq, sq]
    exact hasProd_pair (f := fun x => groupedFactor (binomialRegulator (2 * n) (by omega))
      (fun j => coefficient (2 * n) (j.val + 1)) M x) hp
  · have hT := binomialRegulator_tendsto_product n r hrn ev h0' s hs hsn hW' (C / 2) α hα
      hBF' (fun m => coef m / 2) hQ'
    have hint : (∫ t, t⁻¹ * (heatK ev t - heatS (fun m => coef m / 2) r t) ∂heatMeasure) =
        (1 / 2) * ∫ t, t⁻¹ * (heatK (pairSpectrum ev) t - heatS coef r t) ∂heatMeasure := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [heatK_pair ev hsumK t ht, heatS_half]
      ring
    rw [hint] at hT
    have e1 : -(1 / 4) * ∫ t, t⁻¹ * (heatK (pairSpectrum ev) t - heatS coef r t) ∂heatMeasure =
        -(1 / 2) * ((1 / 2) *
          ∫ t, t⁻¹ * (heatK (pairSpectrum ev) t - heatS coef r t) ∂heatMeasure) := by ring
    have e2 : -(Real.pi / 4) * (2 * etaHeat ev) = -(Real.pi / 2) * etaHeat ev := by ring
    rw [etaHeat_pair ev hsum, e2, e1]
    exact hT

end PVEta
