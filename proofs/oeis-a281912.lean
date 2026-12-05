import OMAStatements.S_oeis_a281912
import Mathlib

namespace OMA.S_oeis_a281912
open Finset Nat

def kC (n : ℕ) : ℚ := ∑ p ∈ antidiagonal n, ((p.1 + 1 : ℕ) : ℚ) / p.2 !

def kD (n : ℕ) : ℚ := ∑ p ∈ antidiagonal n, 1 / (p.2 ! : ℚ)

theorem kB (n : ℕ) : a n = n ! * ∑ k ∈ range (n + 1), ((k + 1).choose 2 : ℚ) / (n - k)! := by
  rw [sum_range_succ', a, show Icc 2 (n + 1) = Ico 2 (n + 2) from rfl, sum_Ico_eq_sum_range]
  congr 1
  simp
  refine sum_congr rfl fun k _ => ?_
  rw [show n + 1 - (2 + k) = n - (k + 1) by omega, add_comm 2]

theorem kE (n : ℕ) : e n = n ! * kD n := by
  rw [e, kD, ← Nat.sum_antidiagonal_swap]
  simp only [Prod.snd_swap]
  rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ => 1 / (i ! : ℚ)), mul_sum]
  simp [div_eq_mul_inv]

theorem kF (n : ℕ) : n ! * kC n = n * (n ! * kD n) + 1 := by
  induction n with
  | zero => simp [kC, kD]
  | succ n ih =>
    simp only [kC, kD, Nat.sum_antidiagonal_succ] at *
    simp only [Nat.cast_succ, add_div, sum_add_distrib, factorial_succ] at *
    push_cast
    field_simp
    linear_combination (n + 1) * ih

theorem part2 (n : ℕ) : a (n + 1) = (n + 1) * (a n + e (n + 1) - e n) := by
  rw [kB, kB, kE, kE, ← Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => ((i + 1).choose 2 : ℚ) / j !), ← Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => ((i + 1).choose 2 : ℚ) / j !), Nat.sum_antidiagonal_succ]
  have := kF n
  simp only [kC, kD, Nat.sum_antidiagonal_succ, Nat.choose_succ_succ (_ + 1) 1, Nat.choose_one_right] at *
  simp only [Nat.cast_add, add_div, sum_add_distrib, factorial_succ, zero_add, Nat.choose_eq_zero_of_lt one_lt_two] at *
  push_cast at *
  field_simp
  linear_combination (n + 1) * this

end OMA.S_oeis_a281912

theorem OMA.solution : type_of% @OMA.S_oeis_a281912.main := by
  refine ⟨fun n _ => ?_, fun n hn => ?_⟩
  · rw [OMA.S_oeis_a281912.kB, OMA.S_oeis_a281912.A, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_comm 1 n, add_comm 1 j, Nat.stirlingSecond_succ_self_left, Nat.factorial_succ n]
    simp [Nat.factorial]
    field_simp
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simpa using OMA.S_oeis_a281912.part2 k
