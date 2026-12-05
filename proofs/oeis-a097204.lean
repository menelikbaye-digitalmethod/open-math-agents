import OMAStatements.S_oeis_a097204
import Mathlib

def OMA.v (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), (n.descFactorial k : ℤ)

open OMA OMA.S_oeis_a097204 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a097204.main := by
  have A n : a n = v n - 2 ^ n := by
    have h := congrArg (Nat.cast : ℕ → ℤ) (Nat.sum_range_choose n)
    push_cast at h
    simp only [a, v, mul_sub, mul_one, sum_sub_distrib, h, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
      mul_comm]
  have V n : v (n + 1) = (n + 1) * v n + 1 := by
    simp only [v, sum_range_succ', Nat.descFactorial_zero, Nat.succ_descFactorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, ← mul_sum]
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel, A, V, Nat.cast_add, Nat.cast_ofNat, Nat.reduceSubDiff]
  ring
