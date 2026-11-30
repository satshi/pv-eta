import PVEta.Zeta

/-!
# Pinned statements

This file restates, in unfolded form, the main definitions and the principal
theorems quoted in `README.md` and in Appendix A of the manuscript. It contains no
new mathematics. If one of these definitions or theorem statements changes, this
file stops compiling, so their documentation cannot drift silently from the code.
Other declarations named in the README are checked by the build and the axiom
audit but are not restated here.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology BigOperators InnerProductSpace
namespace PVEta

/-! ## Definitions -/

example : heatMeasure = volume.restrict (Ioi (0 : ℝ)) := rfl

example (ev : ℕ → ℝ) (t : ℝ) :
    heatTrace ev t = ∑' k, ev k * Real.exp (-t * ev k ^ 2) := rfl

example (ev : ℕ → ℝ) (t : ℝ) :
    absHeatTrace ev t = ∑' k, |ev k * Real.exp (-t * ev k ^ 2)| := rfl

/-- `η_heat = π^{-1/2} ∫_0^∞ t^{-1/2} T(t) dt`. -/
example (ev : ℕ → ℝ) :
    etaHeat ev = (Real.sqrt Real.pi)⁻¹ * ∫ t in Ioi 0, (Real.sqrt t)⁻¹ * heatTrace ev t := rfl

example (t a : ℝ) : cutoff t a = ∫ u in Ioc 0 a, Real.exp (-t * u ^ 2) := rfl

/-- The physical weight `+1` is not part of a `Regulator`; the stored weights sum to `-1`. -/
example (R : Regulator) : ∑ j, R.weight j = -1 := R.weight_sum

example (R : Regulator) (j : Fin R.count) : 0 < R.scale j := R.scale_pos j

/-- `H_M(t) = ∑_j c_j ∫_0^{b_j M} e^{-tu²} du`. -/
example (R : Regulator) (M t : ℝ) :
    R.kernel M t = ∑ j, R.weight j * cutoff t (R.scale j * M) := rfl

/-- `θ_M(x) = ∑_j c_j arctan(b_j M / x)`. -/
example (R : Regulator) (M x : ℝ) :
    R.angle M x = ∑ j, R.weight j * Real.arctan (R.scale j * M / x) := rfl

example (R : Regulator) (ev : ℕ → ℝ) (M : ℝ) :
    R.phaseLift ev M = ∑' k, R.angle M (ev k) := rfl

/-- `g_M(x) = ∏_j (1 + i b_j M / x)^{c_j}`. -/
example (R : Regulator) (c : Fin R.count → ℤ) (M x : ℝ) :
    groupedFactor R c M x = ∏ j, (1 + ((R.scale j * M / x : ℝ) : ℂ) * Complex.I) ^ c j := rfl

example (z : ℂ) : normalize z = z / (‖z‖ : ℂ) := rfl

example (a : ℝ) : unitPhase a = Complex.exp (a * Complex.I) := rfl

/-! ## The four hypotheses, in both directions -/

example (ev : ℕ → ℝ) (K : ℝ → ℝ → ℝ) (h : SpectralHypotheses ev K) :
    (∀ k, ev k ≠ 0) ∧
    (∀ t, 0 < t → Summable fun k => |ev k * Real.exp (-t * ev k ^ 2)|) ∧
    (∀ M, 0 < M →
      Integrable (fun t => |K M t| * absHeatTrace ev t) (volume.restrict (Ioi 0))) ∧
    Integrable (fun t => (Real.sqrt t)⁻¹ * |heatTrace ev t|) (volume.restrict (Ioi 0)) :=
  ⟨h.nonzero, h.heat_summable, h.absolute_integrable, h.eta_integrable⟩

example (ev : ℕ → ℝ) (K : ℝ → ℝ → ℝ)
    (h1 : ∀ k, ev k ≠ 0)
    (h2 : ∀ t, 0 < t → Summable fun k => |ev k * Real.exp (-t * ev k ^ 2)|)
    (h3 : ∀ M, 0 < M →
      Integrable (fun t => |K M t| * absHeatTrace ev t) (volume.restrict (Ioi 0)))
    (h4 : Integrable (fun t => (Real.sqrt t)⁻¹ * |heatTrace ev t|) (volume.restrict (Ioi 0))) :
    SpectralHypotheses ev K :=
  ⟨h1, h2, h3, h4⟩

/-! ## Principal theorems -/

example (x a : ℝ) (hx : x ≠ 0) (ha : 0 ≤ a) :
    (∫ t in Ioi 0, cutoff t a * mode x t) = Real.arctan (a / x) :=
  scalar_arctan_identity x a hx ha

example (R : Regulator) (ev : ℕ → ℝ) (hs : SpectralHypotheses ev R.kernel)
    (M : ℝ) (hM : 0 < M) :
    HasSum (fun k => R.angle M (ev k)) (∫ t in Ioi 0, R.kernel M t * heatTrace ev t) :=
  R.hasSum_angle ev hs M hM

example (R : Regulator) (ev : ℕ → ℝ) (hs : SpectralHypotheses ev R.kernel) :
    Tendsto (R.phaseLift ev) atTop (𝓝 (-(Real.pi / 2) * etaHeat ev)) :=
  R.tendsto_phaseLift ev hs

/-- The main product theorem quoted in the README. -/
example (R : Regulator) (c : Fin R.count → ℤ) (hc : ∀ j, R.weight j = (c j : ℝ))
    (ev : ℕ → ℝ) (hs : SpectralHypotheses ev R.kernel) :
    Tendsto (fun M : ℝ => ∏' k, normalize (groupedFactor R c M (ev k))) atTop
      (𝓝 (unitPhase (-(Real.pi / 2) * etaHeat ev))) :=
  R.tendsto_normalized_product c hc ev hs

example (R : Regulator) (ev : ℕ → ℝ) (hs : SpectralHypotheses ev R.kernel) :
    Tendsto (fun M => unitPhase (R.phaseLift ev M / 2)) atTop
      (𝓝 (unitPhase (-(Real.pi / 4) * etaHeat ev))) :=
  R.tendsto_halfPhase ev hs

/-! ## The Weyl and Bismut–Freed form -/

/-- (W) and (BF), together with `Q` vanishing odd moments, imply the four hypotheses. -/
example (R : Regulator) (Q : ℕ) (hQ : 0 < Q)
    (hmom : ∀ q < Q, ∑ j, R.weight j * R.scale j ^ (2 * q + 1) = 0)
    (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0)
    (s : ℝ) (hs : 0 < s) (hsQ : s < 2 * (Q : ℝ) + 1)
    (hW : Summable fun k => (|ev k| ^ s)⁻¹)
    (C α : ℝ) (hα : -(1 / 2) < α)
    (hBF : ∀ t, 0 < t → t ≤ 1 → |heatTrace ev t| ≤ C * t ^ α) :
    SpectralHypotheses ev R.kernel :=
  R.spectralHypotheses_of_weyl_bf Q hQ hmom ev h0 s hs hsQ hW C α hα hBF

/-- `∑_{j=0}^N (-1)^j binom(N, j) j^k = 0` for `k < N`. -/
example (N k : ℕ) (hk : k < N) :
    ∑ j ∈ Finset.range (N + 1), (-1 : ℤ) ^ j * (N.choose j : ℤ) * (j : ℤ) ^ k = 0 :=
  altMoment_eq_zero N k hk

/-- Theorem 3.1, phase part, for the binomial regulator of order `2r`. -/
example (r : ℕ) (hr : 0 < r) (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0)
    (s : ℝ) (hs : 0 < s) (hsr : s < 2 * (r : ℝ) + 1)
    (hW : Summable fun k => (|ev k| ^ s)⁻¹)
    (C α : ℝ) (hα : -(1 / 2) < α)
    (hBF : ∀ t, 0 < t → t ≤ 1 → |heatTrace ev t| ≤ C * t ^ α) :
    Tendsto (fun M : ℝ => ∏' k, normalize (groupedFactor (binomialRegulator (2 * r) (by omega))
        (fun j => coefficient (2 * r) (j.val + 1)) M (ev k))) atTop
      (𝓝 (unitPhase (-(Real.pi / 2) * etaHeat ev))) :=
  binomialRegulator_tendsto_of_weyl_bf r hr ev h0 s hs hsr hW C α hα hBF

/-! ## The spectral eta function (Lemma 2.2) -/

/-- `η(s) = ∑_k λ_k (λ_k²)^{-(s+1)/2} = ∑_k sgn(λ_k)|λ_k|^{-s}`. -/
example (ev : ℕ → ℝ) (s : ℂ) :
    etaSeries ev s = ∑' k, (ev k : ℂ) * (((ev k ^ 2 : ℝ)) : ℂ) ^ (-((s + 1) / 2)) := rfl

/-- Every holomorphic continuation of the eta series to `Re s > -1 - 2α` takes the
value `η_heat` at `0`. -/
example (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0)
    (s0 : ℝ) (hs0 : 0 < s0) (hW : Summable fun k => (|ev k| ^ s0)⁻¹)
    (C α : ℝ) (hα : -(1 / 2) < α)
    (hBF : ∀ t, 0 < t → t ≤ 1 → |heatTrace ev t| ≤ C * t ^ α)
    (G : ℂ → ℂ) (hG : DifferentiableOn ℂ G {s : ℂ | -1 - 2 * α < s.re})
    (hGs : ∀ s : ℂ, s0 < s.re → G s = etaSeries ev s) :
    G 0 = etaHeat ev :=
  eq_etaHeat_of_continuation ev h0 s0 hs0 hW C α hα hBF G hG hGs

/-- Theorem 3.1, phase part, stated with the continued spectral eta function. -/
example (r : ℕ) (hr : 0 < r) (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0)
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
  binomialRegulator_tendsto_spectralEta r hr ev h0 s0 hs0 hsr hW C α hα hBF G hG hGs

/-! ## Negative physical mass and zero modes (Theorem 5.1) -/

/-- The PV factor (5.1) with masses `μ_j M`, `μ_j = 2j - 1`. -/
example (N : ℕ) (M x : ℝ) :
    negMassFactor N M x = ∏ j ∈ Finset.range (N + 1),
      ((x : ℂ) + Complex.I * (((2 * (j : ℝ) - 1) * M : ℝ) : ℂ)) ^ coefficient N j := rfl

/-- The auxiliary positive-scale regulator: weights `c_j sgn(μ_j)/2`, scales `|μ_j|`. -/
example (N : ℕ) (hN : 0 < N) (j : Fin (N + 1)) :
    (negMassRegulator N hN).weight j =
      if j.val = 0 then -1 / 2 else (coefficient N j.val : ℝ) / 2 := rfl

example (N : ℕ) (hN : 0 < N) (j : Fin (N + 1)) :
    (negMassRegulator N hN).scale j = if j.val = 0 then 1 else 2 * (j.val : ℝ) - 1 := rfl

/-- The normalized factor of a nonzero eigenvalue is `exp(2iθ)`. -/
example (N : ℕ) (hN : 0 < N) (M x : ℝ) (hx : x ≠ 0) :
    normalize (negMassFactor N M x) = unitPhase (2 * (negMassRegulator N hN).angle M x) :=
  normalize_negMassFactor N hN M x hx

/-- Equation (5.7): a zero eigenvalue contributes the phase `-1`. -/
example (N : ℕ) (hN : 0 < N) (M : ℝ) (hM : M ≠ 0) :
    normalize (negMassFactor N M 0) = -1 :=
  normalize_negMassFactor_zero N hN M hM

/-- Equation (5.2). -/
example (N : ℕ) (hN : 0 < N) (ev : ℕ → ℝ)
    (hs : SpectralHypotheses ev (negMassRegulator N hN).kernel) (h : ℕ) :
    Tendsto (fun M : ℝ => normalize (negMassFactor N M 0) ^ h *
        ∏' k, normalize (negMassFactor N M (ev k))) atTop
      (𝓝 (unitPhase (-Real.pi * (etaHeat ev + h)))) :=
  negMass_tendsto N hN ev hs h

/-- Equation (5.3), with `h = 2d`. -/
example (N : ℕ) (hN : 0 < N) (ev : ℕ → ℝ)
    (hs : SpectralHypotheses ev (negMassRegulator N hN).kernel) (d : ℕ) :
    Tendsto (fun M : ℝ => normalize (negMassFactor N M 0) ^ d *
        unitPhase ((negMassRegulator N hN).phaseLift ev M)) atTop
      (𝓝 (unitPhase (-(Real.pi / 2) * (etaHeat ev + 2 * d)))) :=
  negMass_tendsto_halfPhase N hN ev hs d

/-- The odd moments of the auxiliary regulator of order `2r` vanish below `2r`. -/
example (r : ℕ) (hr : 0 < r) (q : ℕ) (hq : q < r) :
    ∑ j, (negMassRegulator (2 * r) (by omega)).weight j *
      (negMassRegulator (2 * r) (by omega)).scale j ^ (2 * q + 1) = 0 :=
  negMassRegulator_odd_moment r hr q hq

/-- Theorem 5.1, phase part, with (W), (BF) and the continued spectral eta function. -/
example (r : ℕ) (hr : 0 < r) (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0)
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
  negMass_tendsto_spectralEta r hr ev h0 s0 hs0 hsr hW C α hα hBF G hG hGs h

/-! ## The modulus (Section 3.3, Theorem 3.1) -/

example (ev : ℕ → ℝ) (t : ℝ) : heatK ev t = ∑' k, Real.exp (-t * ev k ^ 2) := rfl

/-- `B_M(t) = ∑_{j=0}^N c_j e^{-t m_j²}` with `c_0 = 1`, `m_0 = 0`. -/
example (R : Regulator) (M t : ℝ) :
    R.heatB M t = 1 + ∑ j, R.weight j * Real.exp (-t * (R.scale j * M) ^ 2) := rfl

/-- `log|g_M(x)| = (1/2) ∑_j c_j log(1 + (b_j M/x)²)`. -/
example (R : Regulator) (M x : ℝ) :
    R.logModulus M x = (1 / 2) * ∑ j, R.weight j * Real.log (1 + (R.scale j * M / x) ^ 2) :=
  rfl

/-- The subtracted heat terms `∑_{m ≤ r} a_m t^{-(m+1/2)}`. -/
example (coef : ℕ → ℝ) (r : ℕ) (t : ℝ) :
    heatS coef r t = ∑ m ∈ Finset.range (r + 1), coef m * t ^ (-((m : ℝ) + 1 / 2)) := rfl

/-- The modulus of a grouped factor. -/
example (R : Regulator) (c : Fin R.count → ℤ) (hc : ∀ j, R.weight j = (c j : ℝ)) (M x : ℝ) :
    groupedFactor R c M x =
      Complex.exp ((R.logModulus M x : ℂ) + (R.angle M x : ℂ) * Complex.I) :=
  R.groupedFactor_eq_exp c hc M x

/-- Frullani's identity. -/
example (x a : ℝ) (hx : x ≠ 0) (ha : 0 ≤ a) :
    (∫ t in Ioi 0, (1 - Real.exp (-t * a)) / t * Real.exp (-t * x ^ 2)) =
      Real.log (1 + a / x ^ 2) :=
  frullani x a hx ha

/-- Lemma 3.3: the heat moments of `B_M` vanish. -/
example (R : Regulator) (M : ℝ) (hM : 0 < M) (m : ℕ)
    (hmomE : ∀ q, 0 < q → q ≤ m → ∑ j, R.weight j * R.scale j ^ (2 * q) = 0)
    (hmomO : ∑ j, R.weight j * R.scale j ^ (2 * m + 1) = 0) :
    IntegrableOn (fun t => t ^ (-1 - ((m : ℝ) + 1 / 2)) * R.heatB M t) (Ioi 0) ∧
    (∫ t in Ioi 0, t ^ (-1 - ((m : ℝ) + 1 / 2)) * R.heatB M t) = 0 :=
  R.integral_heatB_rpow M hM m hmomE hmomO

/-- Equation (3.30): `∑_λ log|g_M(λ)| → -(1/2) ∫_0^∞ Q(t) dt/t`. -/
example (R : Regulator) (P : ℕ) (hP : 0 < P)
    (hmomE : ∀ q, 0 < q → q < P → ∑ j, R.weight j * R.scale j ^ (2 * q) = 0)
    (r : ℕ) (hrP : r < P) (hmomO : ∀ m ≤ r, ∑ j, R.weight j * R.scale j ^ (2 * m + 1) = 0)
    (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0) (s : ℝ) (hs : 0 < s) (hsP : s < 2 * (P : ℝ))
    (hW : Summable fun k => (|ev k| ^ s)⁻¹) (coef : ℕ → ℝ)
    (hQ : Integrable (fun t => t⁻¹ * (heatK ev t - heatS coef r t)) heatMeasure) :
    Tendsto (fun M : ℝ => ∑' k, R.logModulus M (ev k)) atTop
      (𝓝 (-(1 / 2) * ∫ t in Ioi 0, t⁻¹ * (heatK ev t - heatS coef r t))) :=
  R.tendsto_logModulus P hP hmomE r hrP hmomO ev h0 s hs hsP hW coef hQ

/-- Theorem 3.1, equation (3.5), for the binomial regulator of order `2n`. -/
example (n r : ℕ) (hrn : r < n) (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0) (s : ℝ) (hs : 0 < s)
    (hsn : s < 2 * (n : ℝ)) (hW : Summable fun k => (|ev k| ^ s)⁻¹) (C α : ℝ)
    (hα : -(1 / 2) < α) (hBF : ∀ t, 0 < t → t ≤ 1 → |heatTrace ev t| ≤ C * t ^ α)
    (coef : ℕ → ℝ)
    (hQ : Integrable (fun t => t⁻¹ * (heatK ev t - heatS coef r t)) heatMeasure) :
    Tendsto (fun M : ℝ => ∏' k, groupedFactor (binomialRegulator (2 * n) (by omega))
        (fun j => coefficient (2 * n) (j.val + 1)) M (ev k)) atTop
      (𝓝 (((Real.exp (-(1 / 2) * ∫ t in Ioi 0, t⁻¹ * (heatK ev t - heatS coef r t)) : ℝ) : ℂ) *
        unitPhase (-(Real.pi / 2) * etaHeat ev))) :=
  binomialRegulator_tendsto_product n r hrn ev h0 s hs hsn hW C α hα hBF coef hQ

/-! ## Pfaffians (Section 4, Theorem 4.1) -/

example {ι R : Type*} [CommRing R] (A : ι → ι → R) : pfaffian A [] = 1 := by
  rw [pfaffian]

example {ι R : Type*} [CommRing R] (A : ι → ι → R) (i : ι) (rest : List ι) :
    pfaffian A (i :: rest) = ∑ k : Fin rest.length,
      (-1) ^ (k : ℕ) * A i (rest.get k) * pfaffian A (rest.eraseIdx k) := by
  rw [pfaffian]

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (Q : Quaternionic E)

example (u v : E) : Q.omega u v = ⟪Q.J u, v⟫_ℂ := rfl

example (D : E → E) (m : ℝ) (u v : E) :
    Q.formA D m u v = Q.omega u (D v + (Complex.I * m) • v) := rfl

/-- `ω` and `A_m` are skew-symmetric. -/
example (u v : E) : Q.omega v u = -Q.omega u v := Q.omega_swap u v

example (D : E → E) (hD : ∀ u v, ⟪D u, v⟫_ℂ = ⟪u, D v⟫_ℂ)
    (hJD : ∀ u, Q.J (D u) = D (Q.J u)) (m : ℝ) (u v : E) :
    Q.formA D m v u = -Q.formA D m u v :=
  Q.formA_swap D hD hJD m u v

/-- Equation (4.6). -/
example (D : E → E) (μ m : ℝ) (l : List E) (hl : ∀ v ∈ l, D v = (μ : ℂ) • v) :
    pfaffian (Q.formA D m) l =
      ((μ : ℂ) + Complex.I * m) ^ (l.length / 2) * pfaffian Q.omega l :=
  Q.pfaffian_formA D μ m l hl

/-- `Pf(ω) = 1` on an orthonormal list `e₁, Je₁, …, e_d, Je_d`. -/
example (es : List E) (horth : (Q.quatList es).Pairwise fun u v => ⟪u, v⟫_ℂ = 0)
    (hnorm : ∀ e ∈ es, ⟪e, e⟫_ℂ = 1) :
    pfaffian Q.omega (Q.quatList es) = 1 :=
  Q.pfaffian_omega_quatList es horth hnorm

/-- The PV ratio of Pfaffians on one eigenspace is `g_M(μ)^d`. -/
example (R : Regulator) (c : Fin R.count → ℤ) (hc : ∀ j, R.weight j = (c j : ℝ))
    (D : E → E) (hJD : ∀ u, Q.J (D u) = D (Q.J u)) (μ M : ℝ) (hμ : μ ≠ 0) (es : List E)
    (hes : ∀ e ∈ es, D e = (μ : ℂ) • e)
    (horth : (Q.quatList es).Pairwise fun u v => ⟪u, v⟫_ℂ = 0)
    (hnorm : ∀ e ∈ es, ⟪e, e⟫_ℂ = 1) :
    pfaffian (Q.formA D 0) (Q.quatList es) *
        ∏ j, pfaffian (Q.formA D (R.scale j * M)) (Q.quatList es) ^ c j =
      groupedFactor R c M μ ^ es.length :=
  Q.pfaffian_ratio_quatList R c hc D hJD μ M hμ es hes horth hnorm

end

example (ev : ℕ → ℝ) (i : ℕ) : pairSpectrum ev i = ev (i / 2) := rfl

/-- Theorem 4.1, spectral part: `P_M² = Z_M` and `P_M → 𝒩^{1/2} e^{-iπη/4}`. -/
example (n r : ℕ) (hrn : r < n) (ev : ℕ → ℝ)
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
      (𝓝 (((Real.exp (-(1 / 4) * ∫ t in Ioi 0,
          t⁻¹ * (heatK (pairSpectrum ev) t - heatS coef r t)) : ℝ) : ℂ) *
        unitPhase (-(Real.pi / 4) * etaHeat (pairSpectrum ev)))) :=
  binomialRegulator_pfaffian n r hrn ev h0 s hs hsn hW C α hα hBF coef hQ

/-! ## Massless determinants with the kernel omitted (Proposition 5.2) -/

/-- `Q̃(t) = K'(t) - S(t) + h 1_{(0,1]}(t)`, with `K'` over the nonzero eigenvalues. -/
example (ev : ℕ → ℝ) (coef : ℕ → ℝ) (r h : ℕ) (t : ℝ) :
    heatQprimed ev coef r h t =
      heatK ev t - heatS coef r t + (Ioc (0 : ℝ) 1).indicator (fun _ => (h : ℝ)) t := rfl

/-- `β = ∫_0^1 b(u) du/u + ∫_1^∞ (b(u) - 1) du/u`, equation (5.11). -/
example (R : Regulator) :
    R.betaConst = (∫ u in Ioc 0 1, R.heatB 1 u / u) + ∫ u in Ioi 1, (R.heatB 1 u - 1) / u :=
  rfl

/-- Equation (5.11). -/
example (R : Regulator) :
    Tendsto (fun M : ℝ => (∫ t in Ioc 0 1, R.heatB M t / t) - 2 * Real.log M) atTop
      (𝓝 R.betaConst) :=
  R.tendsto_integral_heatB_div

/-- Proposition 5.2, equation (5.9): `M^{-h} |Z'_M| → C_N(D)`. -/
example (n r : ℕ) (hrn : r < n) (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0) (s : ℝ) (hs : 0 < s)
    (hsn : s < 2 * (n : ℝ)) (hW : Summable fun k => (|ev k| ^ s)⁻¹) (C α : ℝ)
    (hα : -(1 / 2) < α) (hBF : ∀ t, 0 < t → t ≤ 1 → |heatTrace ev t| ≤ C * t ^ α)
    (coef : ℕ → ℝ) (h : ℕ)
    (hQ : Integrable (fun t => t⁻¹ * heatQprimed ev coef r h t) heatMeasure) :
    Tendsto (fun M : ℝ => (M ^ h)⁻¹ * ‖∏' k, groupedFactor (binomialRegulator (2 * n)
        (by omega)) (fun j => coefficient (2 * n) (j.val + 1)) M (ev k)‖) atTop
      (𝓝 (Real.exp (-(1 / 2) * (∫ t in Ioi 0, t⁻¹ * heatQprimed ev coef r h t) +
        (h / 2) * (binomialRegulator (2 * n) (by omega)).betaConst))) :=
  binomialRegulator_tendsto_primed n r hrn ev h0 s hs hsn hW C α hα hBF coef h hQ

/-- Proposition 5.2, Pfaffian part: phase `exp(-iπη/4)` and `M^{-h/2}|P'_M| → C_N^{1/2}`. -/
example (n r : ℕ) (hrn : r < n) (ev : ℕ → ℝ)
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
        (-(1 / 2) * (∫ t in Ioi 0, t⁻¹ * heatQprimed (pairSpectrum ev) coef r (2 * d) t) +
          ((2 * d : ℕ) / 2) * (binomialRegulator (2 * n) (by omega)).betaConst)))) :=
  binomialRegulator_pfaffian_primed n r hrn ev h0 s hs hsn hW C α hα hBF coef d hQ

/-! ## The zeta-regularized determinant (Proposition 3.4) -/

example (ev : ℕ → ℝ) (s : ℂ) : zetaSeries ev s = ∑' k, (((ev k ^ 2 : ℝ)) : ℂ) ^ (-s) := rfl

example (ev : ℕ → ℝ) (coef : ℕ → ℝ) (r : ℕ) (t : ℝ) :
    heatQ ev coef r t = heatK ev t - heatS coef r t := rfl

example (β : ℝ) : zetaDomain β = {s : ℂ | -β < s.re ∧ (s.im ≠ 0 ∨ s.re < 1 / 2)} := rfl

example (ev : ℕ → ℝ) (coef : ℕ → ℝ) (r : ℕ) (s : ℂ) :
    zetaCont ev coef r s = (Complex.Gamma s)⁻¹ *
      (mellin (fun t => (((Ioc (0 : ℝ) 1).indicator (heatQ ev coef r) t : ℝ) : ℂ)) s +
        ∑ m ∈ Finset.range (r + 1), (coef m : ℂ) / (s - ((m : ℂ) + 1 / 2)) +
        mellin (fun t => (((Ioi (1 : ℝ)).indicator (heatK ev) t : ℝ) : ℂ)) s) := rfl

/-- `∫_0^∞ t^{s-1} K(t) dt = Γ(s) ζ_{D²}(s)` for `Re s > s₀/2`. -/
example (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0) (s0 : ℝ) (hs0 : 0 < s0)
    (hW : Summable fun k => (|ev k| ^ s0)⁻¹) (s : ℂ) (hs : s0 / 2 < s.re) :
    mellin (fun t => (heatK ev t : ℂ)) s = Complex.Gamma s * zetaSeries ev s :=
  mellin_heatK ev h0 s0 hs0 hW s hs

/-- The continuation exists and `ζ'_{D²}(0) = ∫_0^∞ Q(t) dt/t`. -/
example (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0) (s0 : ℝ) (hs0 : 0 < s0)
    (hW : Summable fun k => (|ev k| ^ s0)⁻¹) (coef : ℕ → ℝ) (r : ℕ) (C β : ℝ) (hβ : 0 < β)
    (hQ : ∀ t, 0 < t → t ≤ 1 → |heatQ ev coef r t| ≤ C * t ^ β) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (zetaDomain β) ∧
      (∀ z, max (s0 / 2) ((r : ℝ) + 1) < z.re → G z = zetaSeries ev z) ∧
      deriv G 0 = ((∫ t in Ioi 0, t⁻¹ * heatQ ev coef r t : ℝ) : ℂ) :=
  exists_zeta_continuation ev h0 s0 hs0 hW coef r C β hβ hQ

/-- Equation (3.34): `Γ(s) ζ_{D²}(s) = ∫_0^∞ t^{s-1} Q(t) dt` on `-β < Re s < 1/2`. -/
example (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0) (s0 : ℝ) (hs0 : 0 < s0)
    (hW : Summable fun k => (|ev k| ^ s0)⁻¹) (coef : ℕ → ℝ) (r : ℕ) (C β : ℝ) (hβ : 0 < β)
    (hQ : ∀ t, 0 < t → t ≤ 1 → |heatQ ev coef r t| ≤ C * t ^ β)
    (s : ℂ) (hs1 : -β < s.re) (hs2 : s.re < 1 / 2) (hΓ : ∀ m : ℕ, s ≠ -m) :
    Complex.Gamma s * zetaCont ev coef r s = mellin (fun t => (heatQ ev coef r t : ℂ)) s :=
  gamma_mul_zetaCont ev h0 s0 hs0 hW coef r C β hβ hQ s hs1 hs2 hΓ

/-- Any holomorphic continuation `G` of `ζ_{D²}` has `G'(0) = ∫_0^∞ Q(t) dt/t`. -/
example (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0) (s0 : ℝ) (hs0 : 0 < s0)
    (hW : Summable fun k => (|ev k| ^ s0)⁻¹) (coef : ℕ → ℝ) (r : ℕ) (C β : ℝ) (hβ : 0 < β)
    (hQ : ∀ t, 0 < t → t ≤ 1 → |heatQ ev coef r t| ≤ C * t ^ β)
    (G : ℂ → ℂ) (hG : DifferentiableOn ℂ G (zetaDomain β)) (c : ℝ)
    (hGζ : ∀ z ∈ zetaDomain β, c < z.re → G z = zetaSeries ev z) :
    deriv G 0 = ((∫ t in Ioi 0, t⁻¹ * heatQ ev coef r t : ℝ) : ℂ) :=
  deriv_zeta_zero ev h0 s0 hs0 hW coef r C β hβ hQ G hG c hGζ

/-- Proposition 3.4, equation (3.33): `𝒩(D) = (det_ζ D²)^{1/2}`. -/
example (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0) (s0 : ℝ) (hs0 : 0 < s0)
    (hW : Summable fun k => (|ev k| ^ s0)⁻¹) (coef : ℕ → ℝ) (r : ℕ) (C β : ℝ) (hβ : 0 < β)
    (hQ : ∀ t, 0 < t → t ≤ 1 → |heatQ ev coef r t| ≤ C * t ^ β)
    (G : ℂ → ℂ) (hG : DifferentiableOn ℂ G (zetaDomain β)) (c : ℝ)
    (hGζ : ∀ z ∈ zetaDomain β, c < z.re → G z = zetaSeries ev z) :
    Real.exp (-(1 / 2) * ∫ t in Ioi 0, t⁻¹ * heatQ ev coef r t) =
      Real.sqrt (Real.exp (-(deriv G 0).re)) :=
  modulus_eq_sqrt_det_zeta ev h0 s0 hs0 hW coef r C β hβ hQ G hG c hGζ

/-- Theorem 3.1 with Proposition 3.4: `Z_M → (det_ζ D²)^{1/2} exp(-iπη/2)`. -/
example (n r : ℕ) (hrn : r < n) (ev : ℕ → ℝ) (h0 : ∀ k, ev k ≠ 0) (s : ℝ) (hs : 0 < s)
    (hsn : s < 2 * (n : ℝ)) (hW : Summable fun k => (|ev k| ^ s)⁻¹) (C α : ℝ)
    (hα : -(1 / 2) < α) (hBF : ∀ t, 0 < t → t ≤ 1 → |heatTrace ev t| ≤ C * t ^ α)
    (coef : ℕ → ℝ) (C' β : ℝ) (hβ : 0 < β)
    (hQ : ∀ t, 0 < t → t ≤ 1 → |heatQ ev coef r t| ≤ C' * t ^ β)
    (G : ℂ → ℂ) (hG : DifferentiableOn ℂ G (zetaDomain β)) (c : ℝ)
    (hGζ : ∀ z ∈ zetaDomain β, c < z.re → G z = zetaSeries ev z) :
    Tendsto (fun M : ℝ => ∏' k, groupedFactor (binomialRegulator (2 * n) (by omega))
        (fun j => coefficient (2 * n) (j.val + 1)) M (ev k)) atTop
      (𝓝 (((Real.sqrt (Real.exp (-(deriv G 0).re)) : ℝ) : ℂ) *
        unitPhase (-(Real.pi / 2) * etaHeat ev))) :=
  binomialRegulator_tendsto_det_zeta n r hrn ev h0 s hs hsn hW C α hα hBF coef C' β hβ hQ
    G hG c hGζ

end PVEta

