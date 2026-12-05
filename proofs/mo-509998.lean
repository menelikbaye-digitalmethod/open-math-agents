import OMAStatements.S_mo_509998
import Mathlib

open OMA.S_mo_509998

private theorem blows (n : ℕ) : Relation.ReflTransGen BoundaryMove (List.replicate n 1) [] := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    rw [List.replicate_succ]
    exact ih.head (BoundaryMove.blowDown _ 1 rfl)

theorem OMA.solution : type_of% @OMA.S_mo_509998.main := by
  intro B
  obtain ⟨n, hn⟩ := exists_nat_gt B
  refine ⟨List.replicate n 1, blows n, ?_⟩
  simp [traceEuler, traceHandles]
  omega
