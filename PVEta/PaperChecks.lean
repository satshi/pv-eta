import PVEta.Product
import PVEta.Symmetric
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Checks of explicit formulas in the manuscript

Each declaration verifies a concrete formula of `paper/pv_eta_invariant_en.tex`;
the docstrings give the equation or statement number in the compiled PDF.
These are algebraic facts and do not use `SpectralHypotheses`. The symmetric-spectrum
checks of Section 6.2 are in `PVEta/Symmetric.lean`.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology BigOperators
namespace PVEta

/-! ## Corollary 3.2, equation (3.7): the order-four grouped factor -/

lemma ofReal_add_mul_I_ne_zero {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 := by
  rw [← Complex.mk_eq_add_mul_I]
  intro h
  exact hx (congrArg Complex.re h)

/-- The grouped factor of `orderFour` is the rational function displayed in (3.7),
`x (x+2iM)^6 (x+4iM) / ((x+iM)^4 (x+3iM)^4)`. -/
theorem orderFour_groupedFactor (M x : ℝ) (hx : x ≠ 0) :
    groupedFactor orderFour ![-4, 6, -4, 1] M x =
      (x : ℂ) * ((x : ℂ) + 2 * M * Complex.I) ^ 6 * ((x : ℂ) + 4 * M * Complex.I) /
        (((x : ℂ) + M * Complex.I) ^ 4 * ((x : ℂ) + 3 * M * Complex.I) ^ 4) := by
  have hX0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have h1 : (x : ℂ) + M * Complex.I ≠ 0 := ofReal_add_mul_I_ne_zero hx M
  have h3 : (x : ℂ) + 3 * M * Complex.I ≠ 0 := by
    simpa using ofReal_add_mul_I_ne_zero hx (3 * M)
  have key : ∀ b : ℝ, (1 + ((b * M / x : ℝ) : ℂ) * Complex.I) =
      ((x : ℂ) + (b : ℂ) * M * Complex.I) / x := by
    intro b
    push_cast
    field_simp
  have expand : groupedFactor orderFour ![-4, 6, -4, 1] M x =
      (1 + ((1 * M / x : ℝ) : ℂ) * Complex.I) ^ (-4 : ℤ) *
        (1 + ((2 * M / x : ℝ) : ℂ) * Complex.I) ^ (6 : ℤ) *
        (1 + ((3 * M / x : ℝ) : ℂ) * Complex.I) ^ (-4 : ℤ) *
        (1 + ((4 * M / x : ℝ) : ℂ) * Complex.I) ^ (1 : ℤ) := by
    unfold groupedFactor
    exact Fin.prod_univ_four _
  have zm4 : ∀ z : ℂ, z ^ (-4 : ℤ) = (z ^ 4)⁻¹ := fun z => by
    rw [zpow_neg]
    norm_cast
  have z6 : ∀ z : ℂ, z ^ (6 : ℤ) = z ^ 6 := fun z => by norm_cast
  rw [expand, key 1, key 2, key 3, key 4]
  simp only [Complex.ofReal_one, Complex.ofReal_ofNat, one_mul]
  rw [zm4, zm4, z6, zpow_one, div_pow, div_pow, div_pow, inv_div, inv_div,
    div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, div_eq_div_iff]
  · ring
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ hX0))
      (pow_ne_zero _ h3)) hX0
  · exact mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h3)

/-! ## Equation (3.22): the majorant constant `2^N - 1` -/

/-- For the binomial regulator, `∑_{j≥1} |c_j| = 2^N - 1`, the constant in (3.22). -/
theorem binomialRegulator_bound (N : ℕ) (hN : 0 < N) :
    (binomialRegulator N hN).bound = 2 ^ N - 1 := by
  have habs : ∀ j : ℕ, |(coefficient N j : ℝ)| = (N.choose j : ℝ) := by
    intro j
    simp [coefficient, abs_mul, abs_pow]
  have hsum : ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) = 2 ^ N := by
    exact_mod_cast Nat.sum_range_choose N
  rw [Finset.sum_range_succ'] at hsum
  simp only [Nat.choose_zero_right, Nat.cast_one] at hsum
  dsimp only [Regulator.bound, binomialRegulator]
  simp only [habs]
  rw [show (∑ j : Fin N, (N.choose (j.val + 1) : ℝ)) =
      ∑ j ∈ Finset.range N, (N.choose (j + 1) : ℝ) from
    Fin.sum_univ_eq_sum_range (fun j => (N.choose (j + 1) : ℝ)) N]
  linarith

/-! ## Equations (3.31)–(3.32): the Gamma constants -/

/-- `Γ(-1/2) = -2√π`, the constant in (3.31). -/
theorem gamma_neg_half : Real.Gamma (-1 / 2) = -2 * Real.sqrt Real.pi := by
  have h := Real.Gamma_add_one (show (-1 / 2 : ℝ) ≠ 0 by norm_num)
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq] at h
  linarith

/-- `Γ(-3/2) = 4√π/3`, the constant in (3.32). -/
theorem gamma_neg_three_halves : Real.Gamma (-3 / 2) = 4 * Real.sqrt Real.pi / 3 := by
  have h := Real.Gamma_add_one (show (-3 / 2 : ℝ) ≠ 0 by norm_num)
  rw [show (-3 / 2 : ℝ) + 1 = -1 / 2 by norm_num, gamma_neg_half] at h
  linarith

/-! ## Section 4: negative binomial weights are even -/

/-- If `N` is even and `j` is odd, then `binom N j` is even. In the Pfaffian
construction of Section 4 this lets the inverse Pfaffians be paired into
inverse determinants. -/
theorem choose_even_of_even_of_odd {N j : ℕ} (hN : Even N) (hj : Odd j) :
    Even (N.choose j) := by
  obtain ⟨m, rfl⟩ := hj
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Even.zero
  · obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    have h : (n + 1) * n.choose (2 * m) = (n + 1).choose (2 * m + 1) * (2 * m + 1) :=
      Nat.succ_mul_choose_eq n (2 * m)
    have heven : Even ((n + 1).choose (2 * m + 1) * (2 * m + 1)) := by
      rw [← h]
      exact hN.mul_right _
    rcases Nat.even_mul.mp heven with h1 | h1
    · exact h1
    · exact absurd h1 (Nat.not_even_iff_odd.mpr ⟨m, rfl⟩)

/-! ## Theorem 5.1, equation (5.7): the zero-mode factor is a negative real number -/

lemma prod_zpow_eq_zpow_sum₀ {ι : Type*} (s : Finset ι) (f : ι → ℤ) {a : ℂ} (ha : a ≠ 0) :
    ∏ i ∈ s, a ^ f i = a ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ ha]

/-- With masses `μ_j M`, `μ_j = 2j - 1`, a zero eigenvalue contributes
`∏_{j=0}^N (i μ_j M)^{c_j} = -∏_{j=1}^N μ_j^{c_j}`, equation (5.7). -/
theorem zeroMode_factor (N : ℕ) (hN : 0 < N) (M : ℝ) (hM : M ≠ 0) :
    ∏ j ∈ Finset.range (N + 1),
        (Complex.I * (((2 * (j : ℝ) - 1) * M : ℝ) : ℂ)) ^ coefficient N j =
      -(((∏ j ∈ Finset.range N, (2 * (j : ℝ) + 1) ^ coefficient N (j + 1) : ℝ)) : ℂ) := by
  have hIM : Complex.I * (M : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hM)
  have hc0 : coefficient N 0 = 1 := by simp [coefficient]
  have hsum : ∑ j ∈ Finset.range N, coefficient N (j + 1) = -1 := by
    have h := coefficient_sum N hN
    rw [Finset.sum_range_succ', hc0] at h
    linarith
  have h0 : (Complex.I * (((2 * ((0 : ℕ) : ℝ) - 1) * M : ℝ) : ℂ)) ^ coefficient N 0 =
      -(Complex.I * M) := by
    rw [hc0, zpow_one]
    push_cast
    ring
  have hfac : ∀ j : ℕ,
      (Complex.I * (((2 * ((j + 1 : ℕ) : ℝ) - 1) * M : ℝ) : ℂ)) ^ coefficient N (j + 1) =
        (Complex.I * M) ^ coefficient N (j + 1) *
          (((2 * (j : ℝ) + 1 : ℝ) : ℂ)) ^ coefficient N (j + 1) := by
    intro j
    rw [← mul_zpow]
    congr 1
    push_cast
    ring
  rw [Finset.prod_range_succ', h0]
  simp_rw [hfac]
  rw [Finset.prod_mul_distrib, prod_zpow_eq_zpow_sum₀ _ _ hIM, hsum, zpow_neg_one]
  push_cast
  rw [show ∀ a b : ℂ, a⁻¹ * b * -a = -(b * (a⁻¹ * a)) from fun a b => by ring,
    inv_mul_cancel₀ hIM, mul_one]

/-- The real number `∏_{j=1}^N μ_j^{c_j}` in (5.7) is positive, so the
zero-mode factor is strictly negative. -/
theorem zeroMode_product_pos (N : ℕ) :
    0 < ∏ j ∈ Finset.range N, (2 * (j : ℝ) + 1) ^ coefficient N (j + 1) :=
  Finset.prod_pos fun _ _ => zpow_pos (by positivity) _

end PVEta
