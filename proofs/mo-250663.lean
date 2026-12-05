import OMAStatements.S_mo_250663

open OMA.S_mo_250663 Matrix
open scoped Matrix.Norms.L2Operator

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250663.main) := fun h => by
  have I (v : Fin 2 → ℝ) (h : ∀ i, v i ≠ 0) : (diagonal v)⁻¹ = diagonal v⁻¹ :=
    inv_eq_right_inv (by simp [h])
  have := h 2 (diagonal ![2, 2]) (by simp [Fin.forall_fin_two]) ![1, 3] (by simp [Fin.forall_fin_two])
  rw [← diagonal_one, diagonal_add, diagonal_add] at this
  norm_num [condNum, I, Fin.forall_fin_two, l2_opNorm_diagonal, Pi.norm_def, Finset.univ_fin2] at this
