import OMAStatements.S_oeis_a192348
import Mathlib

def OMA.u : ℕ → ℤ × ℤ × ℤ × ℤ
  | 0 => (1, 0, 0, 1)
  | n+1 => ((u n).2.2.1, (u n).2.2.2, 2*(u n).2.2.2 + 2*(u n).1,
      2*((u n).2.2.2 + (u n).2.2.1) + 2*(u n).2.1)

open Polynomial OMA OMA.S_oeis_a192348 in
theorem OMA.solution : type_of% @OMA.S_oeis_a192348.main := by
  have m : (X^2 - X - 1 : ℤ[X]).Monic := by monicity!
  have A (n : ℕ) : a (n+1) = (u n).1 := by
    have ⟨s, t, hs, ht⟩ : ∃ s t, p n = (X^2-X-1)*s + (C (u n).1 + C (u n).2.1 * X) ∧
        p (n+1) = (X^2-X-1)*t + (C (u n).2.2.1 + C (u n).2.2.2 * X) := by
      induction n with
      | zero => exact ⟨0, 0, by simp [p, u], by simp [p, u]⟩
      | succ n ih =>
        obtain ⟨s, t, hs, ht⟩ := ih
        exact ⟨t, 2*X*t + C (2*(u n).2.2.2) - p n - C (-2) * s, ht,
          by simp [p, u, hs, ht]; ring⟩
    rw [a, reduce, Nat.add_sub_cancel, hs, add_modByMonic, self_mul_modByMonic m, (modByMonic_eq_self_iff m).2
      ((show degree _ ≤ 1 by compute_degree).trans_lt (by
        rw [show (X^2-X-1 : ℤ[X]).degree = 2 by compute_degree!]
        norm_num))]
    simp [-eq_intCast, coeff_C]
  constructor
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [A, u]
    ring
  · rw [G, PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
    ext (_ | _ | _ | _ | _ | n) <;>
    simp [pow_succ, mul_sub, mul_add, sub_mul, add_mul, ← mul_assoc, PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_X, PowerSeries.coeff_mul_C, ← map_ofNat (PowerSeries.C : ℚ →+* _), A, u]
      <;> ring
