import OMAStatements.S_mo_374537
import Mathlib

open OMA.S_mo_374537

private def nodes (i : Fin 2) : ZMod 2 := i.val

private def doubledRow : Fin 2 ↪ Fin 2 ⊕ Fin 2 :=
  ⟨fun i => if i = 0 then Sum.inl 0 else Sum.inr 0, by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all⟩

theorem OMA.solution : type_of% @OMA.S_mo_374537.main := by
  intro h
  have hv : (Matrix.vandermonde nodes).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    decide +kernel
  have hz : ((encoder 2 nodes).submatrix doubledRow id).det = 0 := by
    rw [Matrix.det_fin_two]
    decide +kernel
  exact h 2 nodes hv doubledRow hz
