import OMAStatements.S_oeis_a192748
import Mathlib

def OMA.w : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => ((w n).2 + 3 * ((n : ℤ) + 1), (w n).1 + (w n).2)

open Polynomial OMA OMA.S_oeis_a192748 in
theorem OMA.A (n : ℕ) : a (n + 1) = (w n).2 := by
  have m : (X ^ 2 - X - 1 : ℤ[X]).Monic := by monicity!
  have ⟨s, hs⟩ : ∃ s, p n = (X ^ 2 - X - 1) * s + (C (w n).1 + C (w n).2 * X) := by
    induction n with
    | zero => exact ⟨0, by simp [p, w]⟩
    | succ n ih =>
      obtain ⟨s, hs⟩ := ih
      exact ⟨X * s + C (w n).2, by simp [p, w, hs]; ring⟩
  rw [a, Nat.add_sub_cancel, hs, add_modByMonic, self_mul_modByMonic m, (modByMonic_eq_self_iff m).2
    ((show degree _ ≤ 1 by compute_degree).trans_lt (by
      rw [show (X ^ 2 - X - 1 : ℤ[X]).degree = 2 by compute_degree!]
      norm_num))]
  simp [-eq_intCast, coeff_C]

open PowerSeries OMA in
theorem OMA.solution : type_of% @OMA.S_oeis_a192748.main := by
  rw [show ((X ^ 2 + X - 1) * (X - 1) ^ 2 : ℚ⟦X⟧) = X ^ 4 - X ^ 3 - 2 * X ^ 2 + 3 * X - 1 by ring,
    show ((1 - X) * (1 - X - X ^ 2) : ℚ⟦X⟧) = 1 - 2 * X + X ^ 3 by ring]
  constructor <;> ext (_ | _ | _ | _ | _ | n) <;> simp [pow_succ, mul_sub, mul_add, add_mul, ← mul_assoc,
    coeff_succ_mul_X, coeff_succ_X_mul, coeff_X, coeff_mul_C, ← map_ofNat (C : ℚ →+* _), A, w] <;> ring
