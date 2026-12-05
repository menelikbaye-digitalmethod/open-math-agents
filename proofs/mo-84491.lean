import OMAStatements.S_mo_84491
import Mathlib

open OMA.S_mo_84491

theorem OMA.solution : type_of% @OMA.S_mo_84491.main := by
  refine ⟨?_, ?_⟩
  · have h2 : (2 : ZMod 2) = 0 := by decide
    have h : (2 : MvPolynomial (Fin 3) (ZMod 2)) = 0 := by
      rw [← map_ofNat (MvPolynomial.C (σ := Fin 3)) 2, h2, map_zero]
    linear_combination (MvPolynomial.X 0 : MvPolynomial (Fin 3) (ZMod 2)) * h
  · decide
