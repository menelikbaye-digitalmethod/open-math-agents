import OMAStatements.S_arxiv_2112_07619
import Mathlib

-- The characteristic polynomial factors as (x² - 2φx + 1)(x² - (1 - √5)x + 1). The roots of
-- the first factor are φ ± √φ (since φ² - 1 = φ); the second factor has negative discriminant
-- and constant term 1, so its roots have modulus 1 ≤ φ + √φ.

namespace OMA.P2112_07619

open OMA.S_arxiv_2112_07619 Polynomial

theorem charpoly_A : A.charpoly = X ^ 4 - 2 * X ^ 3 - 2 * X ^ 2 - 2 * X + 1 := by
  rw [Matrix.charpoly, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Matrix.charmatrix_apply, A,
    Matrix.submatrix, Fin.succAbove, Matrix.diagonal]
  ring

theorem phi_eq : φ = (1 + Real.sqrt 5) / 2 := rfl

theorem phi_nonneg : 0 ≤ φ := by
  rw [phi_eq]
  positivity

theorem hr : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem hs : Real.sqrt φ ^ 2 = φ := Real.sq_sqrt phi_nonneg

theorem phi_sq : φ ^ 2 = φ + 1 := by
  rw [phi_eq]
  linear_combination (1 / 4 : ℝ) * hr

theorem one_le_phi : 1 ≤ φ := by
  have := Real.sqrt_nonneg 5
  have h5 : 1 ≤ Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  rw [phi_eq]
  linarith

theorem lam_eq : lam = φ + Real.sqrt φ := rfl

theorem h1 : lam ^ 2 - 2 * φ * lam + 1 = 0 := by
  rw [lam_eq]
  linear_combination hs - phi_sq

theorem root : lam ^ 4 - 2 * lam ^ 3 - 2 * lam ^ 2 - 2 * lam + 1 = 0 := by
  linear_combination (lam ^ 2 - (1 - Real.sqrt 5) * lam + 1) * h1
    + 2 * (lam ^ 2 - (1 - Real.sqrt 5) * lam + 1) * lam * phi_eq + lam ^ 2 * hr

theorem one_le_lam : 1 ≤ lam := by
  rw [lam_eq]
  have := Real.sqrt_nonneg φ
  linarith [one_le_phi]

theorem bound (z : ℂ) (hz : z ^ 4 - 2 * z ^ 3 - 2 * z ^ 2 - 2 * z + 1 = 0) : ‖z‖ ≤ lam := by
  set r := Real.sqrt 5 with hrdef
  set s := Real.sqrt φ with hsdef
  have hrC : (r : ℂ) ^ 2 = 5 := by exact_mod_cast hr
  have hφC : (φ : ℂ) = (1 + r) / 2 := by rw [phi_eq]; push_cast; ring
  have hsC : (s : ℂ) ^ 2 = φ := by exact_mod_cast hs
  have hfac : (z ^ 2 - 2 * (φ : ℂ) * z + 1) * (z ^ 2 - (1 - (r : ℂ)) * z + 1) = 0 := by
    linear_combination hz - 2 * (z ^ 2 - (1 - (r : ℂ)) * z + 1) * z * hφC - z ^ 2 * hrC
  rcases mul_eq_zero.1 hfac with h | h
  · have hφ2C : (φ : ℂ) ^ 2 = φ + 1 := by exact_mod_cast phi_sq
    have h' : (z - (φ + s)) * (z - (φ - s)) = 0 := by
      linear_combination h - hsC + hφ2C
    have hs0 : 0 ≤ s := Real.sqrt_nonneg φ
    have hφ0 := phi_nonneg
    rcases mul_eq_zero.1 h' with h2 | h2
    · rw [sub_eq_zero.1 h2, show ((φ : ℂ) + s) = ((φ + s : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), lam_eq]
    · rw [sub_eq_zero.1 h2, show ((φ : ℂ) - s) = ((φ - s : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, lam_eq, abs_le]
      constructor <;> linarith
  · have hn : ‖z‖ ^ 2 = 1 := by
      obtain ⟨x, y⟩ := z
      have hre := congrArg Complex.re h
      have him := congrArg Complex.im h
      simp [sq] at hre him
      have hr0 : r ^ 2 = 5 := hr
      have hrpos : 0 ≤ r := Real.sqrt_nonneg 5
      have hr2 : r < 3 := by nlinarith
      have hr1 : 2 < r := by nlinarith
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only
      by_cases hy : y = 0
      · subst hy
        nlinarith [sq_nonneg (x - (1 - r) / 2)]
      · have hx : 2 * x = 1 - r := by
          have : y * (2 * x - (1 - r)) = 0 := by linear_combination him
          rcases mul_eq_zero.1 this with h3 | h3
          · exact absurd h3 hy
          · linarith
        nlinarith
    have : ‖z‖ ≤ 1 := by nlinarith [norm_nonneg z]
    linarith [one_le_lam]

end OMA.P2112_07619

open OMA.P2112_07619 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2112_07619.main :=
  ⟨charpoly_A, root, bound⟩
