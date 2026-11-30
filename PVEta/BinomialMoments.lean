import PVEta.WeylBF

/-!
# Moment cancellation for the binomial regulators

`∑_{j=0}^N (-1)^j binom(N, j) j^k = 0` for `k < N`, equation (3.9) of the
manuscript. For even `N = 2r` the odd moments of degree `< N` vanish, so the
Weyl/Bismut–Freed version of the main theorem applies to `binomialRegulator N`
whenever `∑|λ_k|^{-s} < ∞` for some `0 < s < N + 1`.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology BigOperators
namespace PVEta

/-- `∑_{j=0}^N (-1)^j binom(N, j) j^k`. -/
def altMoment (N k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (N + 1), (-1 : ℤ) ^ j * (N.choose j : ℤ) * (j : ℤ) ^ k

/-- Pascal's rule turns the moments of order `N + 1` into those of order `N`. -/
lemma altMoment_succ (N k : ℕ) :
    altMoment (N + 1) k =
      altMoment N k - ∑ m ∈ Finset.range (k + 1), (k.choose m : ℤ) * altMoment N m := by
  have hsplit : ∀ j ∈ Finset.range (N + 1),
      (-1 : ℤ) ^ (j + 1) * ((N + 1).choose (j + 1) : ℤ) * ((j + 1 : ℕ) : ℤ) ^ k =
        -((-1 : ℤ) ^ j * (N.choose j : ℤ) * ((j : ℤ) + 1) ^ k) +
          (-1 : ℤ) ^ (j + 1) * (N.choose (j + 1) : ℤ) * ((j + 1 : ℕ) : ℤ) ^ k := by
    intro j _
    rw [Nat.choose_succ_succ', Nat.cast_add, pow_succ]
    push_cast
    ring
  have hA : ∑ j ∈ Finset.range (N + 1), (-1 : ℤ) ^ j * (N.choose j : ℤ) * ((j : ℤ) + 1) ^ k =
      ∑ m ∈ Finset.range (k + 1), (k.choose m : ℤ) * altMoment N m := by
    unfold altMoment
    simp_rw [add_pow, one_pow, mul_one, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hB : ∑ j ∈ Finset.range (N + 1),
      (-1 : ℤ) ^ (j + 1) * (N.choose (j + 1) : ℤ) * ((j + 1 : ℕ) : ℤ) ^ k +
        (-1 : ℤ) ^ 0 * (N.choose 0 : ℤ) * ((0 : ℕ) : ℤ) ^ k = altMoment N k := by
    unfold altMoment
    rw [← Finset.sum_range_succ' (fun j => (-1 : ℤ) ^ j * (N.choose j : ℤ) * (j : ℤ) ^ k) (N + 1),
      Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
  have h0 : ((N + 1).choose 0 : ℤ) = (N.choose 0 : ℤ) := by simp
  rw [altMoment, Finset.sum_range_succ', Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, h0, hA, add_assoc, hB]
  ring

/-- `∑_{j=0}^N (-1)^j binom(N, j) j^k = 0` for `k < N`. -/
theorem altMoment_eq_zero (N k : ℕ) (hk : k < N) : altMoment N k = 0 := by
  induction N generalizing k with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ N ih =>
    have hz : ∑ m ∈ Finset.range k, (k.choose m : ℤ) * altMoment N m = 0 :=
      Finset.sum_eq_zero fun m hm => by
        rw [ih m (by have := Finset.mem_range.mp hm; omega), mul_zero]
    rw [altMoment_succ, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, hz]
    ring

/-- The odd moments `∑_{j=1}^N c_j j^{2q+1}` of the binomial regulator vanish
when `2q + 1 < N`. -/
theorem binomialRegulator_odd_moment (N : ℕ) (hN : 0 < N) (q : ℕ) (hq : 2 * q + 1 < N) :
    ∑ j, (binomialRegulator N hN).weight j * (binomialRegulator N hN).scale j ^ (2 * q + 1) =
      0 := by
  have h := altMoment_eq_zero N (2 * q + 1) hq
  unfold altMoment at h
  rw [Finset.sum_range_succ'] at h
  simp only [Nat.cast_zero, zero_pow (show 2 * q + 1 ≠ 0 by omega), mul_zero, add_zero] at h
  have h' : ((∑ i ∈ Finset.range N, (-1 : ℤ) ^ (i + 1) * ((N.choose (i + 1) : ℕ) : ℤ) *
      ((i + 1 : ℕ) : ℤ) ^ (2 * q + 1) : ℤ) : ℝ) = 0 := by
    rw [h, Int.cast_zero]
  push_cast at h'
  dsimp only [binomialRegulator]
  rw [show (∑ j : Fin N, ((coefficient N (j.val + 1) : ℤ) : ℝ) * ((j.val : ℝ) + 1) ^ (2 * q + 1)) =
      ∑ j ∈ Finset.range N, ((coefficient N (j + 1) : ℤ) : ℝ) * ((j : ℝ) + 1) ^ (2 * q + 1) from
    Fin.sum_univ_eq_sum_range
      (fun j => ((coefficient N (j + 1) : ℤ) : ℝ) * ((j : ℝ) + 1) ^ (2 * q + 1)) N]
  simp only [coefficient]
  push_cast
  exact h'

/-- The hypotheses of the main theorem for `binomialRegulator (2r)`, from Weyl and
Bismut–Freed type input with `0 < s < 2r + 1`. -/
theorem binomialRegulator_spectralHypotheses_of_weyl_bf (r : ℕ) (hr : 0 < r)
    (eigenvalue : ℕ → ℝ) (h0 : ∀ k, eigenvalue k ≠ 0)
    (s : ℝ) (hs : 0 < s) (hsr : s < 2 * (r : ℝ) + 1)
    (hW : Summable fun k => (|eigenvalue k| ^ s)⁻¹)
    (C α : ℝ) (hα : -(1 / 2) < α)
    (hBF : ∀ t, 0 < t → t ≤ 1 → |heatTrace eigenvalue t| ≤ C * t ^ α) :
    SpectralHypotheses eigenvalue (binomialRegulator (2 * r) (by omega)).kernel :=
  (binomialRegulator (2 * r) (by omega)).spectralHypotheses_of_weyl_bf r hr
    (fun q hq => binomialRegulator_odd_moment (2 * r) (by omega) q (by omega))
    eigenvalue h0 s hs hsr hW C α hα hBF

/-- **Theorem 3.1, phase part, with its analytic input as hypotheses.** For the
binomial regulator of even order `N = 2r`, Weyl-type summability
`∑|λ_k|^{-s} < ∞` with `0 < s < N + 1` and a Bismut–Freed-type bound
`|T(t)| ≤ C t^α` (`α > -1/2`) imply that the normalized PV product tends to
`exp(-iπ η_heat / 2)`. -/
theorem binomialRegulator_tendsto_of_weyl_bf (r : ℕ) (hr : 0 < r)
    (eigenvalue : ℕ → ℝ) (h0 : ∀ k, eigenvalue k ≠ 0)
    (s : ℝ) (hs : 0 < s) (hsr : s < 2 * (r : ℝ) + 1)
    (hW : Summable fun k => (|eigenvalue k| ^ s)⁻¹)
    (C α : ℝ) (hα : -(1 / 2) < α)
    (hBF : ∀ t, 0 < t → t ≤ 1 → |heatTrace eigenvalue t| ≤ C * t ^ α) :
    Tendsto (fun M : ℝ => ∏' k, normalize (groupedFactor (binomialRegulator (2 * r) (by omega))
        (fun j => coefficient (2 * r) (j.val + 1)) M (eigenvalue k))) atTop
      (𝓝 (unitPhase (-(Real.pi / 2) * etaHeat eigenvalue))) :=
  (binomialRegulator (2 * r) (by omega)).tendsto_normalized_product _ (fun _ => rfl) eigenvalue
    (binomialRegulator_spectralHypotheses_of_weyl_bf r hr eigenvalue h0 s hs hsr hW C α hα hBF)

end PVEta
