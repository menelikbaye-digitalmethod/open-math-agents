import OMAStatements.S_arxiv_2407_08048
-- Credit: @Oceanswave

/-! Unitary and transpose-unitary invariance of the triple product field via trace identities. -/

open scoped Matrix
open OMA.S_arxiv_2407_08048 (tripleProductField)

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_08048.main := by
  intro d I _ _ P U hU
  have hmul : ∀ A B : Matrix d d ℂ,
      (star U * A * U) * (star U * B * U) = star U * (A * B) * U := fun A B => by
    rw [mul_assoc (star U * A), ← mul_assoc U, ← mul_assoc U, hU.2, one_mul]; simp only [mul_assoc]
  have hconj : ∀ Q : I → Matrix d d ℂ,
      tripleProductField (fun i => star U * Q i * U) = tripleProductField Q := fun Q => by
    unfold tripleProductField; congr 1; ext z
    have htr : ∀ i j k, Matrix.trace ((star U * Q i * U) * (star U * Q j * U) *
        (star U * Q k * U)) = Matrix.trace (Q i * Q j * Q k) := fun i j k => by
      rw [hmul, hmul, Matrix.trace_mul_cycle, hU.2, one_mul]
    exact ⟨fun ⟨i, j, k, h⟩ => ⟨i, j, k, (htr i j k).symm.trans h⟩,
      fun ⟨i, j, k, h⟩ => ⟨i, j, k, (htr i j k).trans h⟩⟩
  refine ⟨hconj P, (hconj (fun i => (P i)ᵀ)).trans ?_⟩
  unfold tripleProductField; congr 1; ext z
  have ht : ∀ i j k, Matrix.trace ((P i)ᵀ * (P j)ᵀ * (P k)ᵀ) = Matrix.trace (P k * P j * P i) :=
    fun i j k => by
      rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, Matrix.trace_transpose, ← mul_assoc]
  exact ⟨fun ⟨i, j, k, h⟩ => ⟨k, j, i, (ht i j k).symm.trans h⟩,
    fun ⟨i, j, k, h⟩ => ⟨k, j, i, (ht k j i).trans h⟩⟩
