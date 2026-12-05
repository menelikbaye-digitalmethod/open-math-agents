import OMAStatements.S_oeis_a328138
import Mathlib

open OMA.S_oeis_a328138

/-! For n = 2 the congruence k^2 ≡ 1 - k (mod 2) has no solution at all, since k^2 + k = k(k+1)
is always even. So the solution set for n = 2 is empty, hence finite, and the statement as
merged (which quantifies over every n > 1) is false. -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a328138.main) := by
  intro h
  apply h 2 (by norm_num)
  convert Set.finite_empty
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hk
  have h1 : ((k : ℤ) ^ 2 + k) % 2 = 1 := by
    have := Int.ModEq.add_right (k : ℤ) hk
    simp only [Int.ModEq] at this
    push_cast at this
    rw [this]; omega
  have h2 : ((k : ℤ) ^ 2 + k) % 2 = 0 := by
    have : (k : ℤ) ^ 2 + k = k * (k + 1) := by ring
    rw [this, Int.mul_emod]
    rcases Int.emod_two_eq_zero_or_one (k : ℤ) with h | h <;> simp [h, Int.add_emod]
  omega
