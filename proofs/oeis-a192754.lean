import OMAStatements.S_oeis_a192754
import Mathlib

def OMA.u : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n+1 => ((u n).1 + (u n).2, (u n).1 + 5*n+6)

open Polynomial OMA OMA.S_oeis_a192754 in
theorem OMA.solution : type_of% @OMA.S_oeis_a192754.main := by
  have m : (X^2 - X - 1 : ℤ[X]).Monic := by monicity!
  have A (n : ℕ) : a n = (u n).2 := by
    have ⟨s, hs⟩ : ∃ s, p n = (X^2-X-1)*s + (C (u n).2 + C (u n).1 * X) := by
      induction n with
      | zero => exact ⟨0, by simp [p, u]⟩
      | succ n ih =>
        obtain ⟨s, hs⟩ := ih
        exact ⟨X*s + C (u n).1, by simp [p, u, hs]; ring⟩
    rw [a, reduce, hs, add_modByMonic, self_mul_modByMonic m, (modByMonic_eq_self_iff m).2
      ((show degree _ ≤ 1 by compute_degree).trans_lt (by
        rw [show (X^2-X-1 : ℤ[X]).degree = 2 by compute_degree!]
        norm_num))]
    simp [-eq_intCast, coeff_C]
  have K (n : ℕ) : (u n).1 = Nat.fib (n+4) + 4*Nat.fib (n+3) - 5*n - 11 ∧
      (u n).2 = Nat.fib (n+3) + 4*Nat.fib (n+2) - 5 := by
    induction n with
    | zero => simp [u, Nat.fib]
    | succ n ih =>
      simp [u, Nat.fib_add_two] at *
      constructor <;> linarith
  have B (k : ℕ) : A022095 k = Nat.fib (k+1) + 4*Nat.fib k ∧
      A022095 (k+1) = Nat.fib (k+2) + 4*Nat.fib (k+1) := by
    induction k with
    | zero => decide
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      simp [A022095, Nat.fib_add_two] at *
      omega
  refine ⟨?_, fun n => ?_, fun n => ?_⟩
  · rw [G, PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
    ext (_ | _ | _ | n) <;>
    simp [pow_succ, mul_sub, mul_add, sub_mul, add_mul, ← mul_assoc, PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_X, PowerSeries.coeff_mul_C, ← map_ofNat (PowerSeries.C : ℚ →+* _), A, u]
      <;> ring
  · induction n with
    | zero => simp [A, u, A022095]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih, A, A, (K _).2, (K _).2, (B _).2]
      simp [Nat.fib_add_two]
      ring
  · rw [A, (K n).2, A000071, A000071]
    ring
