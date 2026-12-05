import OMAStatements.S_oeis_a159881
import Mathlib.Tactic

open OMA.S_oeis_a159881 Finset

def M (n k : ℕ) : ℕ := ∑ t ∈ range (n+1), (n+1-t)*Nat.stirlingSecond t k

lemma signed (n k : ℕ) : triangle n k = (-1:ℤ)^k * M n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [triangle, M]
  | succ n ih =>
    cases k with
    | zero => simp [triangle, M, sum_range_succ']; ring
    | succ k =>
      rw [triangle, ih, ih, M, M, M, sum_range_succ' _ (n+1)]
      simp [mul_sum, Nat.stirlingSecond_succ_succ, pow_succ, mul_add, sum_add_distrib, mul_left_comm]
      ring

theorem OMA.solution : type_of% @OMA.S_oeis_a159881.main := by
  intro n
  simp [signed, Int.natAbs_mul]
  unfold M; rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (mem_range_succ_iff.1 hm)
  rw [← mul_sum, bellCount, show m+r+1=m+1+r by omega, sum_range_add, sum_eq_zero (s := range r) fun k _ => Nat.stirlingSecond_eq_zero_of_lt (by omega), add_zero]
