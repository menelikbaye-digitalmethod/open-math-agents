import OMAStatements.S_oeis_a192756
import Mathlib

def OMA.u : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n+1 => ((u n).1 + (u n).2, (u n).1 + 5*n+5)

open Polynomial OMA OMA.S_oeis_a192756 in
theorem OMA.solution : type_of% @OMA.S_oeis_a192756.main := by
  have m : (X^2 - X - 1 : ℤ[X]).Monic := by monicity!
  have A (n : ℕ) : a n = (u n).1 := by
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
  have K (n : ℕ) : (u n).1 = 10*Nat.fib (n+1) + 6*Nat.fib n - 5*n - 10 ∧
      (u n).2 = 6*Nat.fib (n+1) + 4*Nat.fib n - 5 := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      simp [u, Nat.fib_add_two] at *
      constructor <;> linarith
  have Q (n : ℕ) : A001924 n + n + 3 = Nat.fib (n+4) := by
    induction n with
    | zero => simp [A001924, Nat.fib]
    | succ n ih =>
      have h1 : A001924 (n+1) = A001924 n + ∑ j ∈ Finset.range (n+2), Nat.fib j :=
        Finset.sum_range_succ _ _
      have h2 : Nat.fib (n+3) = (∑ j ∈ Finset.range (n+2), Nat.fib j) + 1 :=
        Nat.fib_succ_eq_succ_sum (n+2)
      have h3 : Nat.fib (n+5) = Nat.fib (n+3) + Nat.fib (n+4) := Nat.fib_add_two
      show A001924 (n+1) + (n+1) + 3 = Nat.fib (n+5)
      omega
  have Z (k : ℕ) : (A166863 (k+1) : ℤ) = 6*Nat.fib (k+1) + 4*Nat.fib k - 5 ∧
      (A166863 (k+2) : ℤ) = 6*Nat.fib (k+2) + 4*Nat.fib (k+1) - 5 := by
    induction k with
    | zero => simp [A166863]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      simp [A166863, Nat.fib_add_two] at *
      linarith
  refine ⟨?_, fun n hn => ?_, fun n => ?_⟩
  · rw [G, PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
    ext (_ | _ | _ | _ | n) <;>
    simp [pow_succ, mul_sub, mul_add, sub_mul, add_mul, ← mul_assoc, PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_X, PowerSeries.coeff_mul_C, ← map_ofNat (PowerSeries.C : ℚ →+* _), A, u]
      <;> ring
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have q0 := Q k
    have q1 := Q (k+1)
    have q2 := Q (k+2)
    zify at q0 q1 q2
    rw [A, (K _).1]
    simp [Nat.fib_add_two] at *
    linarith
  · induction n with
    | zero => simp [A, u]
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ← ih, A, A, (K _).1, (K _).1, (Z _).1]
      simp [Nat.fib_add_two]
      ring
