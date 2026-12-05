import OMAStatements.S_oeis_a301680
import Mathlib

/-!
# A301680: the closed form follows from the generating function

Write the g.f. as `N / D` with `D = x^8 - x^7 - x + 1 = (1 - x)(1 - x^7)`. Let `f` be the four
first terms of the data, then `(36 n - 2 b(n)) / 7` for `n ≥ 4`. Comparing coefficients shows
`(∑ f n x^n) * D = N`, so `f` is the coefficient sequence of `N / D`. For `n ≥ 12` the comparison
only uses that `b` has period 7.
-/

open PowerSeries

namespace OMA.A301680proof

open OMA.S_oeis_a301680

theorem b_period (k : ℕ) : b (k + 7) = b k := by
  unfold b
  rw [Nat.add_mod_right]

/-- The coefficient sequence: the first four terms, then the closed form. -/
def f (n : ℕ) : ℚ :=
  if n = 0 then 1 else if n = 1 then 4 else if n = 2 then 9 else if n = 3 then 15
  else (36 * (n : ℚ) - 2 * (b n : ℚ)) / 7

theorem f_large (n : ℕ) (h : 4 ≤ n) : f n = (36 * (n : ℚ) - 2 * (b n : ℚ)) / 7 := by
  unfold f
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem mk_mul :
    PowerSeries.mk f * (X ^ 8 - X ^ 7 - X + 1 : ℚ⟦X⟧) =
      (1 + 3 * X + 5 * X ^ 2 + 6 * X ^ 3 + 5 * X ^ 4 + 6 * X ^ 5 + 6 * X ^ 6 + 3 * X ^ 7 +
        X ^ 8 + X ^ 9 - X ^ 11 : ℚ⟦X⟧) := by
  rw [show PowerSeries.mk f * (X ^ 8 - X ^ 7 - X + 1 : ℚ⟦X⟧) =
      X ^ 8 * PowerSeries.mk f - X ^ 7 * PowerSeries.mk f - X ^ 1 * PowerSeries.mk f
        + PowerSeries.mk f by ring,
    show (1 + 3 * X + 5 * X ^ 2 + 6 * X ^ 3 + 5 * X ^ 4 + 6 * X ^ 5 + 6 * X ^ 6 + 3 * X ^ 7 +
        X ^ 8 + X ^ 9 - X ^ 11 : ℚ⟦X⟧) = 1 + C 3 * X ^ 1 + C 5 * X ^ 2 + C 6 * X ^ 3
          + C 5 * X ^ 4 + C 6 * X ^ 5 + C 6 * X ^ 6 + C 3 * X ^ 7 + X ^ 8 + X ^ 9 - X ^ 11 by
      simp only [map_ofNat]; ring]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow, coeff_X_pow_mul', coeff_mk, coeff_one]
  rcases Nat.lt_or_ge n 12 with hn | hn
  · interval_cases n <;> simp [f, b] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
    have h1 : ∀ j, j ≤ 12 → (j ≤ m + 12 ↔ True) := fun j hj => by simp; omega
    have h2 : ∀ j, j ≤ 11 → (m + 12 = j ↔ False) := fun j hj => by simp; omega
    have h3 : ∀ j, j ≤ 12 → m + 12 - j = m + (12 - j) := fun j hj => by omega
    simp (disch := omega) only [h1, h2, h3, if_true, if_false, Nat.reduceSub, mul_zero,
      sub_zero, add_zero]
    rw [f_large (m + 4) (by omega), f_large (m + 5) (by omega), f_large (m + 11) (by omega),
      f_large (m + 12) (by omega)]
    have hb1 : b (m + 11) = b (m + 4) := b_period (m + 4)
    have hb2 : b (m + 12) = b (m + 5) := b_period (m + 5)
    rw [hb1, hb2]
    push_cast
    ring

theorem a301680 : type_of% @OMA.S_oeis_a301680.main := by
  intro n hn
  have hD : constantCoeff (X ^ 8 - X ^ 7 - X + 1 : ℚ⟦X⟧) ≠ 0 := by simp
  have key : (1 + 3 * X + 5 * X ^ 2 + 6 * X ^ 3 + 5 * X ^ 4 + 6 * X ^ 5 + 6 * X ^ 6 + 3 * X ^ 7 +
      X ^ 8 + X ^ 9 - X ^ 11 : ℚ⟦X⟧) * (X ^ 8 - X ^ 7 - X + 1)⁻¹ = PowerSeries.mk f := by
    rw [← mk_mul, mul_assoc, PowerSeries.mul_inv_cancel _ hD, mul_one]
  unfold a
  rw [key, coeff_mk, f_large n hn]
  ring

end OMA.A301680proof

theorem OMA.solution : type_of% @OMA.S_oeis_a301680.main := OMA.A301680proof.a301680
