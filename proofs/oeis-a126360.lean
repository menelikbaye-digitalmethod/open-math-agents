import OMAStatements.S_oeis_a126360
import Mathlib

open Finset Matrix PowerSeries OMA.S_oeis_a126360 in
theorem OMA.solution : type_of% @OMA.S_oeis_a126360.main := by
  have c : adjacency *ᵥ (adjacency *ᵥ (adjacency *ᵥ ones)) =
      (4:ℤ) • (adjacency *ᵥ (adjacency *ᵥ ones)) - (3:ℤ) • (adjacency *ᵥ ones) - ones := by decide
  have R (m : ℕ) : a (m+4) = 4 * a (m+3) - 3 * a (m+2) - a (m+1) := by
    simp only [a, pow_succ, ← mulVec_mulVec, c, mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, sum_sub_distrib, ← mul_sum]
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact R k
  · rw [denominator, generating, numerator, mul_comm,
      show (X^3 + C 3 * X^2 - C 4 * X + 1 : ℤ⟦X⟧) = C 1 * X^0 + C (-4) * X^1 + C 3 * X^2 + C 1 * X^3 by
        simp only [map_neg, map_one]; ring,
      show (-X^3 - C 5 * X^2 + C 2 * X + 1 : ℤ⟦X⟧) = C 1 * X^0 + C 2 * X^1 + C (-5) * X^2 + C (-1) * X^3 by
        simp only [map_neg, map_one]; ring]
    ext n
    simp only [mul_add, map_add, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C, coeff_mk, coeff_C, coeff_X_pow]
    rcases n with _|_|_|_|n
    iterate 4 (simp <;> decide)
    simp [R]
    ring
