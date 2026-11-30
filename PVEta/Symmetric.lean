import PVEta.Product

/-!
# Symmetric spectra (manuscript, Section 6.2)

If an involution of the index set maps each eigenvalue to its negative, then
`T = 0`, `η_heat = 0`, and the regulated phase lift vanishes at every mass.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology BigOperators
namespace PVEta

/-! ## Section 6.2: a symmetric spectrum has `T = 0`, `η_heat = 0`, and `Θ_M = 0` -/

lemma mode_neg (x t : ℝ) : mode (-x) t = -mode x t := by
  simp only [mode, neg_sq, neg_mul]

lemma Regulator.angle_neg (R : Regulator) (M x : ℝ) : R.angle M (-x) = -R.angle M x := by
  simp only [Regulator.angle, div_neg, Real.arctan_neg, mul_neg, Finset.sum_neg_distrib]

/-- If an involution of the index set maps each eigenvalue to its negative,
the heat trace vanishes identically. -/
theorem heatTrace_eq_zero_of_symmetric (eigenvalue : ℕ → ℝ) (σ : ℕ ≃ ℕ)
    (hσ : ∀ k, eigenvalue (σ k) = -eigenvalue k) (t : ℝ) :
    heatTrace eigenvalue t = 0 := by
  have h : heatTrace eigenvalue t = -heatTrace eigenvalue t := by
    unfold heatTrace
    conv_lhs => rw [← σ.tsum_eq (fun k => mode (eigenvalue k) t)]
    simp only [hσ, mode_neg, tsum_neg]
  linarith

theorem etaHeat_eq_zero_of_symmetric (eigenvalue : ℕ → ℝ) (σ : ℕ ≃ ℕ)
    (hσ : ∀ k, eigenvalue (σ k) = -eigenvalue k) : etaHeat eigenvalue = 0 := by
  simp only [etaHeat, heatTrace_eq_zero_of_symmetric eigenvalue σ hσ, mul_zero, integral_zero]

/-- For a symmetric spectrum the regulated phase lift is zero at every mass,
before any limit is taken. No summability is needed. -/
theorem Regulator.phaseLift_eq_zero_of_symmetric (R : Regulator) (eigenvalue : ℕ → ℝ)
    (σ : ℕ ≃ ℕ) (hσ : ∀ k, eigenvalue (σ k) = -eigenvalue k) (M : ℝ) :
    R.phaseLift eigenvalue M = 0 := by
  have h : R.phaseLift eigenvalue M = -R.phaseLift eigenvalue M := by
    unfold Regulator.phaseLift
    conv_lhs => rw [← σ.tsum_eq (fun k => R.angle M (eigenvalue k))]
    simp only [hσ, Regulator.angle_neg, tsum_neg]
  linarith

end PVEta
