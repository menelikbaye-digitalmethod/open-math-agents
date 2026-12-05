import OMAStatements.S_oeis_a192382
import Mathlib

def OMA.w : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | 1 => (1, 0)
  | n + 2 => (4 * (w (n + 1)).2, 2 * (w (n + 1)).1 + 2 * (w (n + 1)).2)

open Polynomial OMA OMA.S_oeis_a192382 in
theorem OMA.A (n : ℕ) : a n = (w n).2 := by
  have m : (X ^ 2 - X - 2 : ℤ[X]).Monic := by monicity!
  have ⟨s, hs⟩ : ∃ s, p n = (X ^ 2 - X - 2) * s + (C (w n).1 + C (w n).2 * X) := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    match n with
    | 0 | 1 => exact ⟨0, by simp [p, w]⟩
    | n + 2 =>
      obtain ⟨s, hs⟩ := ih n (by omega)
      obtain ⟨t, ht⟩ := ih (n + 1) (by omega)
      exact ⟨2 * X * t + 2 * C (w (n + 1)).2 - p n, by simp [p, w, hs, ht]; ring⟩
  rw [a, reduce, hs, add_modByMonic, self_mul_modByMonic m, (modByMonic_eq_self_iff m).2
    ((show degree _ ≤ 1 by compute_degree).trans_lt (by
      rw [show (X ^ 2 - X - 2 : ℤ[X]).degree = 2 by compute_degree!]
      norm_num))]
  simp [-eq_intCast, coeff_C]

open PowerSeries OMA OMA.S_oeis_a192382 in
theorem OMA.solution : type_of% @OMA.S_oeis_a192382.main := by
  have D (n : ℕ) : 12 * (w (n + 1)).2 = 2 ^ (n + 1) * (2 * (-1) ^ (n + 1) + 2 ^ (n + 1)) := by
    induction n using Nat.twoStepInduction with
    | zero => simp [w]
    | one => simp [w]
    | more n h0 h1 =>
      simp only [w] at *
      linear_combination 2 * h1 + 8 * h0
  have E n (hn : 1 ≤ n) : (a n : ℚ) = 2 ^ n * (2 * (-1) ^ n + 2 ^ n) / 12 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have := congrArg (Int.cast : ℤ → ℚ) (D m)
    push_cast at this
    rw [A]
    linear_combination this / 12
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => ?_, ?_⟩
  · rw [E n hn, zpow_sub₀ two_ne_zero, zpow_natCast]
    ring
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [E _ hn, A003683, Nat.add_sub_cancel, zpow_sub₀ two_ne_zero, zpow_natCast]
    ring
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [A, w]
    ring
  rw [G, eq_mul_inv_iff_mul_eq (by simp)]
  ext (_ | _ | _ | n) <;> simp [pow_succ, mul_sub, mul_add, add_mul, ← mul_assoc, coeff_succ_mul_X, coeff_X,
    coeff_mul_C, ← map_ofNat (C : ℚ →+* _), A, w] <;> ring
