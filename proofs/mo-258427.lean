import OMAStatements.S_mo_258427

open Matrix
open OMA.S_mo_258427

theorem OMA.solution : type_of% @OMA.S_mo_258427.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ m n k
    constructor
    · intro A B
      have h (C : Matrix (Fin m ⊕ Fin n) (Fin k) R) :
          compose (fromCols (1 : Matrix (Fin m) (Fin m) R) 0) C = C.toRows₁ ∧
          compose (fromCols 0 (1 : Matrix (Fin n) (Fin n) R)) C = C.toRows₂ := by
        constructor <;> ext i j <;>
          simp [compose, Fintype.sum_sum_type, Matrix.one_apply, toRows₁, toRows₂,
            ite_mul]
      refine ⟨fromRows A B, h _, ?_⟩
      intro C ⟨hA, hB⟩
      rw [(h C).1] at hA
      rw [(h C).2] at hB
      rw [← fromRows_toRows C, hA, hB]
    · intro A B
      have h (C : Matrix (Fin k) (Fin m ⊕ Fin n) R) :
          compose C (fromRows (1 : Matrix (Fin m) (Fin m) R) 0) = C.toCols₁ ∧
          compose C (fromRows 0 (1 : Matrix (Fin n) (Fin n) R)) = C.toCols₂ := by
        constructor <;> ext i j <;>
          simp [compose, Fintype.sum_sum_type, Matrix.one_apply, toCols₁, toCols₂,
            mul_ite, eq_comm]
      refine ⟨fromCols A B, h _, ?_⟩
      intro C ⟨hA, hB⟩
      rw [(h C).1] at hA
      rw [(h C).2] at hB
      rw [← fromCols_toCols C, hA, hB]
  · intro R _ m n A B
    exact trace_mul_comm A B
  · let T : Matrix (Fin 1) (Fin 1) ℕ := of fun _ _ => 2
    refine ⟨T, ?_, ?_, ?_⟩
    · intro n A B h
      ext i j
      have e := congrArg (fun X : Matrix (Fin 1) (Fin n) ℕ => X i j) h
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      simp [mul_apply, T] at e
      omega
    · intro n A B h
      ext i j
      have e := congrArg (fun X : Matrix (Fin n) (Fin 1) ℕ => X i j) h
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      simp [mul_apply, T] at e
      omega
    · rintro ⟨U, hU, _⟩
      have e := congrArg (fun X : Matrix (Fin 1) (Fin 1) ℕ => X 0 0) hU
      simp [mul_apply, T] at e

