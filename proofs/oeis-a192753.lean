import OMAStatements.S_oeis_a192753
import Mathlib

namespace OMA.P192753
open OMA.S_oeis_a192753 Polynomial

def w : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => ((w n).2 + (4 * ((n : ℤ) + 1) + 3), (w n).1 + (w n).2)

lemma A (n : ℕ) : a n = (w n).2 := by
  obtain ⟨s, hs⟩ : ∃ s : ℤ[X], p n = (X ^ 2 - X - 1) * s + (C (w n).2 * X + C (w n).1) := by
    induction n with
    | zero => exact ⟨0, by simp [w, p]⟩
    | succ n ih =>
      obtain ⟨s, hs⟩ := ih
      exact ⟨X * s + C (w n).2, by rw [p, hs]; simp only [w, map_add]; ring⟩
  rw [a, (div_modByMonic_unique s (C (w n).2 * X + C (w n).1) (by monicity!) ⟨by rw [hs]; ring, by
    rw [(by compute_degree! : (X ^ 2 - X - 1 : ℤ[X]).degree = 2)]
    exact degree_linear_le.trans_lt (by norm_num)⟩).2, coeff_add, coeff_C_mul_X, coeff_C]
  simp

end OMA.P192753

open OMA.S_oeis_a192753 OMA.P192753 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a192753.main := by
  rw [show ∀ f : ℤ⟦X⟧, f * ((X ^ 2 + X - 1) * (X - 1) ^ 2) =
      f * X ^ 4 - f * X ^ 3 - (f * X ^ 2 + f * X ^ 2) + (f * X ^ 1 + f * X ^ 1 + f * X ^ 1) - f * X ^ 0
      from fun f => by ring,
    show (X : ℤ⟦X⟧) * (-1 - 5 * X + 2 * X ^ 2) = X ^ 3 * C 2 - X ^ 1 - X ^ 2 * C 5 by simp; ring]
  ext n
  simp only [map_sub, map_add, coeff_mul_X_pow', coeff_mk, coeff_X_pow, coeff_mul_C]
  rcases n with _ | _ | _ | _ | k <;> simp [A, w] <;> ring
