import OMAStatements.S_mo_371175

open Matrix

open OMA.S_mo_371175

theorem OMA.solution : type_of% @OMA.S_mo_371175.main := by
  intro m n p q C
  let e : Fin m × Fin p ≃ Fin (m * p) := finProdFinEquiv
  let A (i : Fin m) : Matrix (Fin p) (Fin (m * p)) ℝ :=
    fun a k => if k = e (i, a) then 1 else 0
  let B (j : Fin n) : Matrix (Fin (m * p)) (Fin q) ℝ :=
    fun k b => C (e.symm k).1 j (e.symm k).2 b
  have hAB (i : Fin m) (j : Fin n) : A i * B j = C i j := by
    ext a b
    change (∑ k, (if k = e (i, a) then 1 else 0) * C (e.symm k).1 j (e.symm k).2 b) =
      C i j a b
    simp [ite_mul]
  refine ⟨m * p, A, B, ?_⟩
  intro u v
  simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    Finset.smul_sum, smul_smul, hAB]
  rw [Finset.sum_comm]
  simp only [mul_comm]
