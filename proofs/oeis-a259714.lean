import OMAStatements.S_oeis_a259714
import Mathlib

open PowerSeries OMA.S_oeis_a259714

theorem OMA.solution : type_of% @OMA.S_oeis_a259714.main := by
  refine (and_iff_left_of_imp fun R => ?_).2 fun n h => ?_
  · set A := mk fun n => (a n : ℚ)
    rw [show A * ((X + 1) * (X ^ 4 + 3 * X ^ 3 + 2 * X - 1)) =
        X ^ 5 * A + C 4 * (X ^ 4 * A) + C 3 * (X ^ 3 * A) + C 2 * (X ^ 2 * A) + X * A - A by simp only [map_ofNat]; ring,
      show (X * (X - 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) : ℚ⟦X⟧) = X ^ 6 - X by ring]
    ext n
    simp [A, coeff_X_pow_mul', coeff_X_pow, coeff_X, coeff_C_mul]
    rcases n with _|_|_|_|_|_|_|n
    iterate 7 norm_num [a, Finset.sum_range_succ]
    simp [R (n + 7) (by omega)]
    ring
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 7 := ⟨n - 7, by omega⟩
  rw [a, show p + 6 = 5 + (p + 1) by ring, Finset.sum_range_add]
  simp [Finset.sum_range_succ, a.eq_2 (p + 1), add_assoc, show ∀ i, 5 + (p + 1) - i = p + 6 - i by omega, show ∀ i, p + 6 - (5 + i) = p + 1 - i by omega]
