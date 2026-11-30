import PVEta.EtaFunction

/-!
# Pinned statements

This file restates, in unfolded form, the definitions and theorems quoted in
`README.md` and in Appendix A of the manuscript. It contains no new mathematics.
If a definition or a theorem statement changes, this file stops compiling, so the
documentation cannot drift silently from the code.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology BigOperators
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

end PVEta
