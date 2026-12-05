import OMAStatements.S_oeis_a108306
import Mathlib

open OMA.S_oeis_a108306 PowerSeries Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a108306.main := by
  have Y (a b : ℤ) (n : ℕ) : (M a b ^ n) 0 1 = ∑ k ∈ range n, a * b ^ k * (M a b ^ (n - (k + 1))) 0 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih, sum_range_succ']
      simp [M, sum_mul, pow_succ]
      rw [add_comm, mul_comm]
      exact congrArg₂ _ (sum_congr rfl fun _ _ => by ring) rfl
  have G (a b : ℤ) (n : ℕ) : invert (s a b) n = (M a b ^ n) 0 0 := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | n
      · simp [invert]
      rw [invert, Fin.sum_univ_eq_sum_range (fun k => s a b (k + 1) * invert (s a b) (n - k)),
        sum_range_succ', pow_succ, Matrix.mul_apply, Fin.sum_univ_two, Y]
      simp [M, s]
      rw [add_comm, ih n (by omega)]
      exact congrArg₂ _ rfl (sum_congr rfl fun k _ => by rw [ih _ (by omega)]; rfl)
  have e : A - C 3 * (X * A) - C 3 * (X ^ 2 * A) = 1 + C 3 * X ^ 1 := by
    simp only [map_ofNat]
    linear_combination (by rw [A, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp), mul_one] :
      A * (1 - 3 * X - 3 * X ^ 2) = 1 + 3 * X)
  have P (n) : coeff n A = (M 5 2 ^ (n + 1)) 0 0 ∧ coeff (n + 1) A = (M 5 2 ^ (n + 2)) 0 0 := by
    have c (n) := congrArg (coeff n) e
    simp [coeff_X_pow_mul', coeff_X, coeff_one] at c
    induction n with
    | zero =>
      have h0 := c 0
      have h1 := c 1
      simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, M] at h0 h1 ⊢
      exact ⟨h0, by linarith⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h := c (n + 2)
      simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, M] at ih h ⊢
      linear_combination h + 3 * ih.2 + 3 * ih.1
  exact ⟨fun a b n _ => G a b n, fun n => by rw [G]; exact ⟨(P n).1, (P n).1⟩⟩
