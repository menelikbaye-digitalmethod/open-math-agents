import OMAStatements.S_arxiv_2212_14590
import Mathlib

/-!
The flux of the isothermal Euler system is `F(ρ, j) = (j, j²/ρ + c² ρ)`. Its Jacobian at `(n, m)`
is `[[0, 1], [c² - m²/n², 2m/n]]`, whose characteristic polynomial is
`α² - (2m/n) α - (c² - m²/n²) = (α - m/n)² - c²`, with roots `m/n ± c`.
-/

open OMA.S_arxiv_2212_14590

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_14590.main := by
  intro c n m _ hn α
  have hn0 : n ≠ 0 := hn.ne'
  -- The four partial derivatives.
  have d11 : deriv (fun ρ => (flux c (ρ, m)).1) n = 0 := by simp [flux]
  have d12 : deriv (fun j => (flux c (n, j)).1) m = 1 := by simp [flux]
  have d21 : deriv (fun ρ => (flux c (ρ, m)).2) n = c ^ 2 - m ^ 2 / n ^ 2 := by
    simp only [flux]
    have h1 := (hasDerivAt_inv hn0).const_mul (m ^ 2)
    have h2 := (hasDerivAt_id n).mul_const (c ^ 2)
    have h : HasDerivAt (fun ρ : ℝ => m ^ 2 / ρ + ρ * c ^ 2) (m ^ 2 * -(n ^ 2)⁻¹ + 1 * c ^ 2) n := by
      refine (h1.add h2).congr_of_eventuallyEq ?_
      filter_upwards with y; simp [div_eq_mul_inv]
    rw [h.deriv]; field_simp; ring
  have d22 : deriv (fun j => (flux c (n, j)).2) m = 2 * m / n := by
    simp only [flux]
    have h : HasDerivAt (fun j : ℝ => j ^ 2 / n + n * c ^ 2) (2 * m / n) m := by
      have h1 := ((hasDerivAt_pow 2 m).div_const n).add_const (n * c ^ 2)
      exact h1.congr_deriv (by norm_num)
    exact h.deriv
  simp only [fluxJacobian, d11, d12, d21, d22]
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Algebra.algebraMap_eq_smul_one, Matrix.det_fin_two]
  simp
  constructor
  · intro h
    have : (α - (m / n + c)) * (α - (m / n - c)) = 0 := by
      field_simp at h ⊢; linear_combination h
    rcases mul_eq_zero.mp this with h1 | h1
    · left; linarith
    · right; linarith
  · rintro (h | h) <;> subst h <;> field_simp <;> ring
