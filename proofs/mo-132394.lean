import OMAStatements.S_mo_132394
import Mathlib

-- Problem: MO 132394, a primitive stochastic matrix sharing the Perron root of a principal
-- submatrix.
-- Upstream: formal-conjectures statements/mo-132394.lean:0 (declaration OMA.S_mo_132394.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Witness: `A = [[0,1/2,1/2],[1/2,1/2,0],[1/2,0,1/2]]`, primitive since `A²` is positive, and
`ρ = 1/2`. Deleting the first row and column leaves `B = diag(1/2,1/2)`, whose only eigenvalue is
`1/2`; and `1/2` is an eigenvalue of `A` (eigenvector `(0,1,-1)`, two equal rows of `A - I/2`). -/

namespace MO132394Aux

open OMA.S_mo_132394

noncomputable def A : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1/2, 1/2; 1/2, 1/2, 0; 1/2, 0, 1/2]

theorem hdet (z : ℂ) :
    (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (A.submatrix Fin.succ Fin.succ).map (fun t => (t : ℂ))).det = (z - 1 / 2) ^ 2 := by
  rw [Matrix.one_fin_two, Matrix.det_fin_two]
  simp [A, Matrix.submatrix]; ring

theorem solve : ∃ (n : ℕ) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (rho : ℝ),
    A.IsPrimitive ∧ (∀ i, ∑ j, A i j = 1) ∧
    0 ≤ rho ∧ rho < 1 ∧ eigen A rho ∧
    eigen (A.submatrix Fin.succ Fin.succ) rho ∧
    ∀ z, eigen (A.submatrix Fin.succ Fin.succ) z → ‖z‖ ≤ rho := by
  refine ⟨2, A, 1 / 2, ⟨?_, ?_⟩, ?_, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.cons_val_two]
  · refine ⟨2, by norm_num, ?_⟩
    intro i j
    rw [pow_two, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.cons_val_two]
  · intro i
    rw [Fin.sum_univ_three]
    fin_cases i <;> norm_num [A, Matrix.cons_val_two]
  · unfold eigen
    rw [Matrix.one_fin_three, Matrix.det_fin_three]
    norm_num [A, Matrix.cons_val_two]
  · unfold eigen
    rw [hdet]
    norm_num
  · intro z hz
    unfold eigen at hz
    rw [hdet] at hz
    have hz2 : z = 1 / 2 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hz
      linear_combination this
    rw [hz2]
    norm_num

end MO132394Aux

theorem OMA.solution : type_of% @OMA.S_mo_132394.main := MO132394Aux.solve
