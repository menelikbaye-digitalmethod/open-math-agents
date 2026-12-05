import OMAStatements.S_oeis_a357061
import Mathlib

open OMA.S_oeis_a357061 in
theorem OMA.solution : type_of% @OMA.S_oeis_a357061.main := by
  intro n o h
  by_cases b : n < 42
  · exact (by decide +kernel : ∀ k<42, Odd k → 5≤k → a k ≠ 8*k^2+4) n b o h
  unfold a
  rw [List.getD_eq_default _ _ (by simp; omega)]
  positivity
