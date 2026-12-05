import OMAStatements.S_mo_226309
import Mathlib

/-!
# The recurrence forces `P j = 0` when the parameter is negative

The right-hand side is a sum of nonnegative terms, while `α * P j ≤ 0`; so `α * P j = 0` and,
`α` being nonzero, `P j = 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_226309.main := by
  intro α hα P hP hrec j hj
  have hs : 0 ≤ ∑ i ∈ Finset.Icc (j + 1) (2 * j + 1), P i := Finset.sum_nonneg (fun i _ => hP i)
  have h1 := hrec j hj
  have h2 := hP j
  by_contra hne
  have hpos : 0 < P j := lt_of_le_of_ne h2 (Ne.symm hne)
  have h3 := mul_neg_of_neg_of_pos hα hpos
  linarith
