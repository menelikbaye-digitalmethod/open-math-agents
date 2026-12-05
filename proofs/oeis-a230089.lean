import OMAStatements.S_oeis_a230089
import Mathlib

open OMA.S_oeis_a230089 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a230089.main := by
  have key (F : ℤ⟦X⟧) : F * ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1)) = X^6*F - X^4*F - X^2*F + F := by ring
  refine ⟨fun n hn => ?_, ?_⟩
  · have z (x : ℂ) (hx : x^4 = 1) (q : ℕ) : x^(4*q) = 1 := by rw [pow_mul, hx, one_pow]
    obtain ⟨q, rfl | rfl | rfl | rfl⟩ : ∃ q, n = 4*q ∨ n = 4*q+1 ∨ n = 4*q+2 ∨ n = 4*q+3 := ⟨n/4, by omega⟩ <;>
    · simp [a, Nat.dvd_iff_mod_eq_zero, show ∀ c, (4*q+c) % 4 = c % 4 by omega, show ∀ c, (4*q+c) % 2 = c % 2 by omega, pow_add, Complex.I_pow_three, z _ Complex.I_pow_four, z (-Complex.I) (by rw [neg_pow, Complex.I_pow_four]; norm_num), z (-1) (by norm_num)]
      ring_nf <;> simp [Complex.I_pow_three] <;> ring
  rw [key, show (-X * (4 * X ^ 5 - X ^ 4 - 2 * X ^ 3 - 2 * X ^ 2 - 2 * X - 1) : ℤ⟦X⟧) = -X^6-X^6-X^6-X^6+X^5+X^4+X^4+X^3+X^3+X^2+X^2+X^1 by ring]
  ext n
  rcases lt_or_ge n 7 with h | h
  · interval_cases n <;> simp [coeff_X_pow_mul', coeff_X_pow, coeff_X, a] <;> omega
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    simp [coeff_X_pow_mul', coeff_X_pow, coeff_X, a]
    split_ifs <;> omega
