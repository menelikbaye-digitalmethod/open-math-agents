import OMAStatements.S_mo_229434

open Matrix Polynomial OMA.S_mo_229434

namespace EdgePolynomial

private theorem pencil_change {V : Type} [Fintype V] [DecidableEq V] (A : Matrix V V ℤ)
    (u v : V) (h : u ≠ v) (t : ℤ) :
    (changeEdge A u v t).charmatrix =
      ((A.charmatrix.updateRow u (A.charmatrix u + (-C t) • Pi.single v 1)).updateRow v
        (A.charmatrix v + (-C t) • Pi.single u 1)) := by
  ext i j
  by_cases hi : i = u <;> by_cases hj : i = v <;> by_cases hju : j = u <;> by_cases hjv : j = v <;>
    simp_all [charmatrix_apply, changeEdge, updateRow_apply, Pi.single_apply, sub_eq_add_neg,
      Matrix.diagonal_apply, add_assoc, add_comm, add_left_comm]

private theorem swapped {V : Type} [Fintype V] [DecidableEq V] (M : Matrix V V ℤ[X])
    (u v : V) (h : u ≠ v) :
    ((M.updateRow u (Pi.single v 1)).updateRow v (Pi.single u 1)).det = -deletedMinor M u v := by
  let D := (M.updateRow u (Pi.single u 1)).updateRow v (Pi.single v 1)
  have he : (M.updateRow u (Pi.single v 1)).updateRow v (Pi.single u 1) =
      D.submatrix (Equiv.swap u v) id := by
    ext i j
    by_cases hu : i = u
    · subst i
      simp [D, submatrix_apply, h, h.symm]
    · by_cases hv : i = v
      · subst i
        simp [D, submatrix_apply, h, h.symm]
      · simp [D, submatrix_apply, Equiv.swap_apply_of_ne_of_ne hu hv, hu, hv]
  rw [he, det_permute]
  simp [D, deletedMinor, Equiv.Perm.sign_swap h]

private theorem expand {V : Type} [Fintype V] [DecidableEq V] (M : Matrix V V ℤ[X])
    (u v : V) (h : u ≠ v) (s : ℤ[X]) :
    ((M.updateRow u (M u + s • Pi.single v 1)).updateRow v
        (M v + s • Pi.single u 1)).det =
    M.det + s * (M.adjugate u v + M.adjugate v u) - s ^ 2 * deletedMinor M u v := by
  rw [det_updateRow_add, det_updateRow_smul]
  rw [updateRow_comm M h _ (M v), updateRow_eq_self, det_updateRow_add, updateRow_eq_self,
    det_updateRow_smul]
  rw [updateRow_comm M h _ (Pi.single u 1), det_updateRow_add, det_updateRow_smul]
  rw [updateRow_comm M h.symm _ (M u), updateRow_eq_self,
    updateRow_comm M h.symm _ (Pi.single v 1), swapped M u v h]
  simp only [adjugate_apply, smul_eq_mul]
  ring

private theorem formula {V : Type} [Fintype V] [DecidableEq V] (A : Matrix V V ℤ)
    (u v : V) (h : u ≠ v) : edgeUpdate A u v := by
  unfold edgeUpdate
  dsimp only
  rw [charpoly, pencil_change A u v h, expand _ u v h]
  by_cases hz : A u v = 0 <;> simp [hz, charpoly] <;> ring

end EdgePolynomial

theorem OMA.solution : type_of% @OMA.S_mo_229434.main := by
  constructor
  · intro n B _ _ i j
    exact EdgePolynomial.formula _ _ _ (by simp)
  · intro V _ _ m part A _ _ _ u v h
    exact EdgePolynomial.formula A u v (fun e => h (congrArg part e))
