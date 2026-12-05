import OMAStatements.S_mo_397507
import Mathlib

open OMA.S_mo_397507

private def aa : Fin 5 → ℝ := ![4, 0, 0, 0, 1]
private def bb : Fin 5 → ℝ := ![6, 24, 36, 24, 6]

private lemma av (z : ℂ) : value aa z = z^4 + 4 := by
  norm_num [value, aa, Fin.sum_univ_succ] <;> ring
private lemma bv (z : ℂ) : value bb z = 6*(z+1)^4 := by
  norm_num [value, bb, Fin.sum_univ_succ] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_397507.main := by
  refine ⟨4, aa, bb, ?_, ⟨1+Complex.I, by simp, ?_⟩, ?_⟩
  · intro i
    fin_cases i <;> norm_num [aa,bb]
  · rw [av]; apply Complex.ext <;> norm_num [pow_succ, Complex.mul_re, Complex.mul_im]
  · intro u hu
    constructor
    · change 1 + u * 6 ≠ 0
      intro h
      have he : u*6 = (-1 : ℂ) := by linear_combination h
      have hh := congrArg norm he
      norm_num [norm_mul,hu] at hh
    · intro z hz
      by_contra! hp
      have e : ‖z+1‖^2 = ‖z‖^2 + 1 + 2*z.re := by
        simp [Complex.sq_norm,Complex.normSq_add]
        <;> ring
      have h₁ : ‖z‖ ≤ ‖z+1‖ := by nlinarith [norm_nonneg (z+1),norm_nonneg z]
      have h₂ : 1 ≤ ‖z+1‖ := by nlinarith [norm_nonneg (z+1),sq_nonneg ‖z‖]
      have p₁ := pow_le_pow_left₀ (norm_nonneg z) h₁ 4
      have p₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h₂ 4
      rw [av,bv] at hz
      have eq : z^4+4 = -(u*(6*(z+1)^4)) := by linear_combination hz
      have eqn := congrArg norm eq
      have tr := norm_add_le (z^4) (4:ℂ)
      norm_num [norm_mul,norm_pow,hu] at eqn tr p₂
      linarith
