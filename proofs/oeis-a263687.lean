import OMAStatements.S_oeis_a263687
import Mathlib

open OMA.S_oeis_a263687 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a263687.main := by
  have P (n : ℕ) : ∀ N, (n < 2 * N → (poch n).re = ∑ k ∈ range N, (n.stirlingFirst (2 * k) : ℤ) * 2 ^ k) ∧
      (n ≤ 2 * N → (poch n).im = ∑ k ∈ range N, (n.stirlingFirst (2 * k + 1) : ℤ) * 2 ^ k) := by
    induction n with
    | zero =>
      intro N
      refine ⟨fun h => ?_, fun _ => by simp [poch]⟩
      obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      simp [poch, sum_range_succ', Nat.mul_succ]
    | succ n ih =>
      intro N
      rw [poch, prod_range_succ, ← poch]
      simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_sqrtd, Zsqrtd.im_sqrtd, Zsqrtd.re_natCast, Zsqrtd.im_natCast]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
        rw [(ih (M + 1)).1 (by omega), (ih M).2 (by omega)]
        simp [sum_range_succ', Nat.stirlingFirst_succ_succ, Nat.mul_succ, mul_sum, sum_add_distrib, add_mul, pow_succ]
        rw [show (n.stirlingFirst 0 : ℤ) * n = 0 by cases n <;> simp, add_zero, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring_nf
      · rw [(ih N).1 (by omega), (ih N).2 (by omega)]
        simp only [Nat.stirlingFirst_succ_succ, sum_mul, ← sum_add_distrib]
        push_cast
        exact sum_congr rfl fun _ _ => by ring
  intro n
  rw [a, (P n (n / 2 + 1)).1 (by omega), mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [Stirling1, ← mul_assoc, ← mul_assoc, ← pow_add, show n + (n - 2 * k) = 2 * (n - k) by have := mem_range.1 hk; omega, pow_mul]
  simp
