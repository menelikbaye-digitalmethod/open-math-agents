import OMAStatements.S_mo_215466
import Mathlib

open OMA.S_mo_215466

theorem OMA.solution : type_of% @OMA.S_mo_215466.main := by
  intro n r s x hs hn hx
  calc (∑ i : Fin n, (x i) ^ 2) ≤ ∑ _i : Fin n, s ^ 2 :=
        Finset.sum_le_sum fun i _ => by nlinarith [sq_abs (x i), abs_nonneg (x i), hx i]
    _ = (n : ℝ) * s ^ 2 := by simp
    _ ≤ r ^ 2 := hn
