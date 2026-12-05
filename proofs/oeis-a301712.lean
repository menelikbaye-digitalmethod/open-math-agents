import OMAStatements.S_oeis_a301712
import Mathlib

/-!
# A301712: the closed form follows from the generating function

Write the g.f. as `N / D` with `D = (1 - x)(1 - x^5)(1 + x^4)`. Let `f 0 = 1` and
`f n = (27 n - b(n) - 5 A014017(n - 2)) / 5` for `n ≥ 1`. Comparing coefficients shows
`(∑ f n x^n) * D = N`, so `f` is the coefficient sequence of `N / D`. For `n ≥ 11` the comparison
uses that `b` has period 5 and that `A014017 (k + 4) = - A014017 k` for every integer `k`.
-/

open PowerSeries

namespace OMA.A301712proof

open OMA.S_oeis_a301712

theorem b_period (k : ℕ) : b (k + 5) = b k := by
  unfold b
  rw [Nat.add_mod_right]

theorem A_shift (k : ℤ) : A014017 (k + 4) = - A014017 k := by
  unfold A014017
  split_ifs <;> omega

/-- The coefficient sequence: the constant term, then the closed form. -/
def f (n : ℕ) : ℚ :=
  if n = 0 then 1
  else (27 * (n : ℚ) - (b n : ℚ) - 5 * (A014017 ((n : ℤ) - 2) : ℚ)) / 5

theorem f_large (n : ℕ) (h : 1 ≤ n) :
    f n = (27 * (n : ℚ) - (b n : ℚ) - 5 * (A014017 ((n : ℤ) - 2) : ℚ)) / 5 := by
  unfold f
  rw [if_neg (by omega)]

theorem mk_mul :
    PowerSeries.mk f * (X ^ 10 - X ^ 9 + X ^ 6 - 2 * X ^ 5 + X ^ 4 - X + 1 : ℚ⟦X⟧) =
      (X ^ 10 + 4 * X ^ 9 + 5 * X ^ 8 + 6 * X ^ 7 + 7 * X ^ 6 + 8 * X ^ 5 + 7 * X ^ 4 +
        6 * X ^ 3 + 5 * X ^ 2 + 4 * X + 1 : ℚ⟦X⟧) := by
  rw [show PowerSeries.mk f * (X ^ 10 - X ^ 9 + X ^ 6 - 2 * X ^ 5 + X ^ 4 - X + 1 : ℚ⟦X⟧) =
      X ^ 10 * PowerSeries.mk f - X ^ 9 * PowerSeries.mk f + X ^ 6 * PowerSeries.mk f
        - C 2 * (X ^ 5 * PowerSeries.mk f) + X ^ 4 * PowerSeries.mk f
        - X ^ 1 * PowerSeries.mk f + PowerSeries.mk f by simp only [map_ofNat]; ring,
    show (X ^ 10 + 4 * X ^ 9 + 5 * X ^ 8 + 6 * X ^ 7 + 7 * X ^ 6 + 8 * X ^ 5 + 7 * X ^ 4 +
        6 * X ^ 3 + 5 * X ^ 2 + 4 * X + 1 : ℚ⟦X⟧) = X ^ 10 + C 4 * X ^ 9 + C 5 * X ^ 8
          + C 6 * X ^ 7 + C 7 * X ^ 6 + C 8 * X ^ 5 + C 7 * X ^ 4 + C 6 * X ^ 3 + C 5 * X ^ 2
          + C 4 * X ^ 1 + 1 by
      simp only [map_ofNat]; ring]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow, coeff_X_pow_mul', coeff_mk, coeff_one]
  rcases Nat.lt_or_ge n 11 with hn | hn
  · interval_cases n <;> simp [f, b, A014017] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
    have h1 : ∀ j, j ≤ 11 → (j ≤ m + 11 ↔ True) := fun j hj => by simp; omega
    have h2 : ∀ j, j ≤ 10 → (m + 11 = j ↔ False) := fun j hj => by simp; omega
    have h3 : ∀ j, j ≤ 11 → m + 11 - j = m + (11 - j) := fun j hj => by omega
    simp (disch := omega) only [h1, h2, h3, if_true, if_false, Nat.reduceSub, mul_zero,
      add_zero]
    rw [f_large (m + 1) (by omega), f_large (m + 2) (by omega), f_large (m + 5) (by omega),
      f_large (m + 6) (by omega), f_large (m + 7) (by omega), f_large (m + 10) (by omega),
      f_large (m + 11) (by omega)]
    obtain ⟨M, hM⟩ : ∃ M : ℤ, M = (m : ℤ) - 1 := ⟨_, rfl⟩
    have e1 : ((m + 1 : ℕ) : ℤ) - 2 = M := by omega
    have e2 : ((m + 2 : ℕ) : ℤ) - 2 = M + 1 := by omega
    have e5 : ((m + 5 : ℕ) : ℤ) - 2 = M + 4 := by omega
    have e6 : ((m + 6 : ℕ) : ℤ) - 2 = M + 5 := by omega
    have e7 : ((m + 7 : ℕ) : ℤ) - 2 = M + 6 := by omega
    have e10 : ((m + 10 : ℕ) : ℤ) - 2 = M + 9 := by omega
    have e11 : ((m + 11 : ℕ) : ℤ) - 2 = M + 10 := by omega
    rw [e1, e2, e5, e6, e7, e10, e11]
    have q10 : A014017 (M + 10) = - A014017 (M + 6) := by
      rw [show M + 10 = M + 6 + 4 by ring]; exact A_shift _
    have q9 : A014017 (M + 9) = - A014017 (M + 5) := by
      rw [show M + 9 = M + 5 + 4 by ring]; exact A_shift _
    have q6 : A014017 (M + 6) = - A014017 (M + 2) := by
      rw [show M + 6 = M + 2 + 4 by ring]; exact A_shift _
    have q5 : A014017 (M + 5) = - A014017 (M + 1) := by
      rw [show M + 5 = M + 1 + 4 by ring]; exact A_shift _
    have q4 : A014017 (M + 4) = - A014017 M := A_shift M
    rw [q10, q9, q6, q5, q4]
    have hb1 : b (m + 6) = b (m + 1) := b_period (m + 1)
    have hb2 : b (m + 11) = b (m + 6) := b_period (m + 6)
    have hb3 : b (m + 10) = b (m + 5) := b_period (m + 5)
    have hb4 : b (m + 7) = b (m + 2) := b_period (m + 2)
    rw [hb2, hb1, hb3, hb4]
    push_cast
    ring

theorem a301712 : type_of% @OMA.S_oeis_a301712.main := by
  intro n hn
  have hD : constantCoeff
      (X ^ 10 - X ^ 9 + X ^ 6 - 2 * X ^ 5 + X ^ 4 - X + 1 : ℚ⟦X⟧) ≠ 0 := by simp
  have key : (X ^ 10 + 4 * X ^ 9 + 5 * X ^ 8 + 6 * X ^ 7 + 7 * X ^ 6 + 8 * X ^ 5 + 7 * X ^ 4 +
      6 * X ^ 3 + 5 * X ^ 2 + 4 * X + 1 : ℚ⟦X⟧) *
      (X ^ 10 - X ^ 9 + X ^ 6 - 2 * X ^ 5 + X ^ 4 - X + 1)⁻¹ = PowerSeries.mk f := by
    rw [← mk_mul, mul_assoc, PowerSeries.mul_inv_cancel _ hD, mul_one]
  unfold a
  rw [key, coeff_mk, f_large n hn]
  ring

end OMA.A301712proof

theorem OMA.solution : type_of% @OMA.S_oeis_a301712.main := OMA.A301712proof.a301712
