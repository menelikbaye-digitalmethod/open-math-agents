import OMAStatements.S_oeis_a182079
import Mathlib

open PowerSeries OMA.S_oeis_a182079

theorem e (n : ℕ) : a n = n * ((n - 1 : ℤ) / 2) / 3 := by
  have h := Rat.floor_intCast_div_natCast (n - 1) 2
  push_cast at h
  simpa [a, h] using Rat.floor_intCast_div_natCast (n * ((n - 1) / 2)) 3

theorem s (k : ℕ) : a (k + 6) = a k + 2 * k + 4 + k % 2 := by
  push_cast [e, show (k + 6 - 1 : ℤ) / 2 = (k - 1) / 2 + 3 by omega]
  ring_nf
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a182079.main := by
  ext n
  rw [show ((1 - X) ^ 3 * (1 + X) ^ 2 * (X ^ 2 - X + 1) * (X ^ 2 + X + 1) : ℤ⟦X⟧) =
      1 - X ^ 1 - X ^ 2 + X ^ 3 - X ^ 6 + X ^ 7 + X ^ 8 - X ^ 9 by ring]
  simp [mul_add, mul_sub, coeff_mul_X_pow', coeff_X_pow, ← pow_add]
  rcases n with _|_|_|_|_|_|_|_|_|m
  iterate 9 simp [e]
  simp [s]
  omega
