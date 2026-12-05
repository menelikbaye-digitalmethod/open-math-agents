import OMAStatements.S_oeis_a192255
import Mathlib

open Polynomial OMA.S_oeis_a192255 in
theorem OMA.solution : type_of% @OMA.S_oeis_a192255.main := by
  have m : (X^2 - X - 1 : ℤ[X]).Monic := by monicity!
  intro n
  have ⟨t, s, v, ht, hs⟩ : ∃ t s v, (X:ℤ[X])^(n+1) = (X^2-X-1)*t +
      (C (Nat.fib n : ℤ) + C (Nat.fib (n+1) : ℤ) * X) ∧ p n = (X^2-X-1)*s +
      (C v + C (∑ i ∈ Finset.Icc 1 (n+1), (i:ℤ)^2 * (Nat.fib (i-1) : ℤ)) * X) := by
    induction n with
    | zero => exact ⟨0, 0, 1, by simp, by simp [p]⟩
    | succ n ih =>
      obtain ⟨t, s, v, ht, hs⟩ := ih
      refine ⟨X*t + C (Nat.fib (n+1) : ℤ), s + C (((n:ℤ)+2)^2) * t,
        v + ((n:ℤ)+2)^2 * Nat.fib n, ?_, ?_⟩
      · rw [pow_succ, ht]
        simp [Nat.fib_add_two]
        ring
      · rw [Finset.sum_Icc_succ_top (by omega), p, hs, ht]
        simp
        ring
  rw [a, Nat.add_sub_cancel, hs, add_modByMonic, self_mul_modByMonic m,
    (modByMonic_eq_self_iff m).2 ((show degree _ ≤ 1 by compute_degree).trans_lt (by
      rw [show (X^2-X-1 : ℤ[X]).degree = 2 by compute_degree!]
      norm_num))]
  simp only [coeff_add, coeff_zero, coeff_C_mul, coeff_X_one, coeff_C_ne_zero one_ne_zero,
    zero_add, mul_one]
