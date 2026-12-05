import OMAStatements.S_mo_353977
import Mathlib

open Matrix Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_353977.main := by
  intro lower upper
  let p : Polynomial ℂ := (X - C Complex.I) ^ 2
  let t : ℝ := |lower 2 p| + |upper 2 p| + 2
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, t; t, 0]
  let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1 - t, 1 + t]
  let M := A.map Complex.ofReal + Complex.I • B.map Complex.ofReal
  have htrace : M.trace = 2 * Complex.I := by
    simp [M, A, B, trace, Fin.sum_univ_two]
    ring
  have hdet : M.det = -1 := by
    simp [M, A, B, det_fin_two]
    linear_combination (1 - (t : ℂ) ^ 2) * Complex.I_mul_I
  have hp : M.charpoly = p := by
    rw [charpoly_fin_two, htrace, hdet]
    dsimp only [p]
    rw [map_mul, map_ofNat, map_neg, map_one]
    have hI : C Complex.I * C Complex.I = (-1 : Polynomial ℂ) := by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    linear_combination -hI
  have hB : B.charpoly = (X - C (1 - t)) * (X - C (1 + t)) := by
    simp [B, charpoly_diagonal, Fin.prod_univ_two]
  refine ⟨2, A, B, ?_, isSymm_diagonal _, ?_⟩
  · apply IsSymm.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  change (∀ z : ℂ, M.charpoly.IsRoot z → 0 < z.im) ∧
    (∃ x : ℝ, B.charpoly.IsRoot x ∧ x < lower 2 M.charpoly) ∧
    (∃ y : ℝ, B.charpoly.IsRoot y ∧ upper 2 M.charpoly < y)
  rw [hp, hB]
  refine ⟨?_, ⟨1 - t, by simp [IsRoot], ?_⟩, ⟨1 + t, by simp [IsRoot], ?_⟩⟩
  · intro z hz
    have h : z = Complex.I := sub_eq_zero.mp <| sq_eq_zero_iff.mp (by simpa [p, IsRoot] using hz)
    simp [h]
  · dsimp [t]
    linarith [neg_abs_le (lower 2 p), abs_nonneg (upper 2 p)]
  · dsimp [t]
    linarith [le_abs_self (upper 2 p), abs_nonneg (lower 2 p)]
