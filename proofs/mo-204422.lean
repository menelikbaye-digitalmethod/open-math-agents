import OMAStatements.S_mo_204422
import Mathlib

/-!
Without the mean-zero restriction no constant works: for the constant functional `F = 1` the left
side is `μ(univ) = 1`, while `DF = 0` makes the right side `C · 0 = 0`.
-/

open OMA.S_mo_204422
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_204422.main := by
  intro μ _ _ _
  rintro ⟨C, hC⟩
  have h := hC (fun _ => 1) (differentiable_const _)
  simp at h
  exact (lt_irrefl _ (lt_of_lt_of_le zero_lt_one h))
