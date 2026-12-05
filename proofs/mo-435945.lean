import OMAStatements.S_mo_435945
import Mathlib

open Matrix in
open scoped ComplexOrder MatrixOrder in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_435945.main) := fun h => by
  obtain ⟨C, hC⟩ := h 2
  set e : ℝ := 1 / (|C| + 2) with he
  have he0 : 0 < e := by positivity
  have hCe : |C| * e < 1 := by
    rw [he, mul_one_div, div_lt_one (by positivity)]; linarith
  set A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 0] with hA
  set H : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, (e : ℂ)] with hH
  have hApsd : A.PosSemidef := by
    rw [hA, posSemidef_diagonal_iff]; intro i; fin_cases i <;> simp
  have hHpsd : H.PosSemidef := by
    rw [hH, posSemidef_diagonal_iff]; intro i; fin_cases i <;> simp [he0.le]
  have hA0 : A ≠ 0 := by
    intro h0; have := congrFun (congrFun h0 0) 0; simp [hA] at this
  have hH0 : H ≠ 0 := by
    intro h0; have := congrFun (congrFun h0 0) 0; simp [hH] at this
  have hsqA : CFC.sqrt A = A := by
    rw [CFC.sqrt_eq_iff A A hApsd.nonneg hApsd.nonneg]
    rw [hA, diagonal_mul_diagonal]; congr 1; ext i; fin_cases i <;> simp
  have hAHA : A * H * A = A := by
    rw [hA, hH, diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; ext i; fin_cases i <;> simp
  have hd : (A.trace + H.trace - 2 * (CFC.sqrt (CFC.sqrt A * H * CFC.sqrt A)).trace).re = e := by
    rw [hsqA, hAHA, hsqA]
    simp [hA, hH, trace, Fin.sum_univ_two]
    ring
  have hF : (∑ i, ∑ j, ‖(A - H) i j‖ ^ 2) = e ^ 2 := by
    simp [hA, hH, Fin.sum_univ_two, diagonal_apply, abs_of_pos he0]
  have key : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.IsHermitian) (x : ℂ),
      M = diagonal ![1, x] → 1 ≤ ⨆ i, hM.eigenvalues i := by
    intro M hM x hMx
    have h1 : (1 : ℝ) ∈ spectrum ℝ M := by
      rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, map_one]
      simp [hMx, det_fin_two, one_apply]
    rw [hM.spectrum_real_eq_range_eigenvalues] at h1
    obtain ⟨i, hi⟩ := h1
    rw [← hi]; exact le_ciSup (Finite.bddAbove_range _) i
  have hmA := key A hApsd.isHermitian 0 hA
  have hmH := key H hHpsd.isHermitian e hH
  have hb := hC A H hApsd hHpsd hA0 hH0
  rw [hd, hF] at hb
  have hm := le_min hmA hmH
  rw [le_div_iff₀ (by linarith)] at hb
  have h2 : e ≤ C * e ^ 2 := by nlinarith
  have h3 : 1 ≤ C * e := by nlinarith
  have h4 : C * e ≤ |C| * e := mul_le_mul_of_nonneg_right (le_abs_self C) he0.le
  linarith
