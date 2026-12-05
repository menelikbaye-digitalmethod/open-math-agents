import OMAStatements.S_oeis_a203472
import Mathlib

open Finset OMA.S_oeis_a203472 in
theorem OMA.solution : type_of% @OMA.S_oeis_a203472.main := by
  have key (m : ℕ) : Nat.superFactorial m ∣ a (m + 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.superFactorial_succ, show a (m + 1 + 1) = a (m + 1) * ∏ i ∈ Ico 3 (m + 4), (i + (m + 4)) by
        unfold a; rw [show m + 1 + 1 + 2 = m + 3 + 1 by omega, prod_Icc_succ_top (by omega)],
        mul_comm (m + 1).factorial, prod_Ico_eq_prod_range, show m + 4 - 3 = m + 1 by omega]
      refine Nat.mul_dvd_mul ih ?_
      convert Nat.factorial_dvd_ascFactorial (m + 7) (m + 1) using 1
      rw [Nat.ascFactorial_eq_prod_range]
      exact prod_congr rfl fun k _ => by omega
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using key m
