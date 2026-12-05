import OMAStatements.S_arxiv_2302_10378
import Mathlib

-- Lemma 3.3 matrices of arXiv:2302.10378. Everything is a finite computation: the determinants are
-- expanded and checked by ring, and they vanish only at z = 0 because they are sums of even powers.

open OMA.S_arxiv_2302_10378 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_10378.main := by
  have d2 : ∀ z : Fin 2 → ℝ, (M24 z).det = -(z 0 ^ 2 + z 1 ^ 2) := by
    intro z
    simp [M24, Matrix.det_fin_two]
    ring
  have d4 : ∀ z : Fin 3 → ℝ, (M37 z).det = (z 0 ^ 2 + z 1 ^ 2) ^ 2 + 4 * z 2 ^ 4 := by
    intro z
    simp [M37, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, Matrix.submatrix]
    ring
  refine ⟨fun z => ⟨?_, ?_, d2 z, ?_⟩, fun z => ⟨?_, ?_, d4 z, ?_⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [M24, Matrix.transpose]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [M24]
  · intro hz
    rw [d2]
    have h : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hz
      ext i
      fin_cases i <;> simp [hc.1, hc.2]
    rcases h with h | h
    · have := pow_pos (sq_pos_of_ne_zero h) 1
      nlinarith [sq_nonneg (z 1)]
    · have := pow_pos (sq_pos_of_ne_zero h) 1
      nlinarith [sq_nonneg (z 0)]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [M37, Matrix.transpose]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [M37] <;>
      first
        | exact Or.inr ⟨0, by simp⟩
        | exact Or.inr ⟨1, by simp⟩
        | exact Or.inr ⟨2, by simp⟩
  · intro hz
    rw [d4]
    have h : z 0 ≠ 0 ∨ z 1 ≠ 0 ∨ z 2 ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hz
      ext i
      fin_cases i <;> simp [hc.1, hc.2.1, hc.2.2]
    have h0 := sq_nonneg (z 0)
    have h1 := sq_nonneg (z 1)
    have h2 : 0 ≤ z 2 ^ 4 := by positivity
    rcases h with h | h | h
    · have : 0 < z 0 ^ 2 := by positivity
      have : 0 < (z 0 ^ 2 + z 1 ^ 2) ^ 2 := by positivity
      linarith
    · have : 0 < z 1 ^ 2 := by positivity
      have : 0 < (z 0 ^ 2 + z 1 ^ 2) ^ 2 := by positivity
      linarith
    · have : 0 < z 2 ^ 4 := by positivity
      have : 0 ≤ (z 0 ^ 2 + z 1 ^ 2) ^ 2 := by positivity
      linarith
  · intro s x
    simp [g, M37, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
