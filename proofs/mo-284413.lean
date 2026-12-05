import OMAStatements.S_mo_284413
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_284413.main := by
  intro m n _ _ u v R S
  have h (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
      (v * (u * A - B * u)).trace = ((v * u) * A).trace - ((u * v) * B).trace := by
    rw [Matrix.mul_sub, trace_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm (v * B) u, ← Matrix.mul_assoc]
  simp only [h]
  constructor
  · rintro ⟨rfl,rfl⟩ A B
    simp [sub_eq_add_neg]
  · intro H
    constructor
    · ext i j
      simpa [Matrix.trace_mul_single] using H (Matrix.single j i 1) 0
    · ext i j
      simpa [Matrix.trace_mul_single] using H 0 (Matrix.single j i 1)
