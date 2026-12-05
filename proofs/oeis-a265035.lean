import OMAStatements.S_oeis_a265035
import Mathlib

open OMA.S_oeis_a265035

/-!
# A265035: the closed form follows from the generating function

Write the g.f. as `N / D`. Let `f n` be `1, 3, 6, 9, 11` for `n < 5` and `3 n - A010892 (n + 1)`
for `n ≥ 5`. Comparing coefficients shows `(∑ f n x^n) * D = N`, so `f` is the coefficient
sequence of `N / D`. For large `n` the comparison uses `A (k + 2) = A (k + 1) - A k` for the
period-6 sequence `A = A010892`.
-/

open PowerSeries

/-- The period-6 sequence `1, 1, 0, -1, -1, 0` satisfies `A (k + 2) = A (k + 1) - A k`. -/
theorem OMA.A265035_rec (k : ℕ) : A010892 (k + 2) =
    A010892 (k + 1) - A010892 k := by
  unfold A010892
  have h := Nat.mod_lt k (show 0 < 6 by norm_num)
  have h1 : (k + 1) % 6 = (k % 6 + 1) % 6 := by omega
  have h2 : (k + 2) % 6 = (k % 6 + 2) % 6 := by omega
  rw [h1, h2]
  generalize k % 6 = r at h
  interval_cases r <;> simp

/-- The coefficient sequence: five initial values, then the closed form. -/
def OMA.f265035 (n : ℕ) : ℚ :=
  if n = 0 then 1 else if n = 1 then 3 else if n = 2 then 6 else if n = 3 then 9
  else if n = 4 then 11 else 3 * (n : ℚ) - (A010892 (n + 1) : ℚ)

theorem OMA.f265035_large (n : ℕ) (h : 5 ≤ n) :
    OMA.f265035 n = 3 * (n : ℚ) - (A010892 (n + 1) : ℚ) := by
  unfold OMA.f265035
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem OMA.mk265035 :
    PowerSeries.mk OMA.f265035 * (1 - 3 * X + 4 * X ^ 2 - 3 * X ^ 3 + X ^ 4 : ℚ⟦X⟧) =
      (1 + X ^ 2 + 2 * X ^ 5 - 2 * X ^ 6 + 2 * X ^ 7 - X ^ 8 : ℚ⟦X⟧) := by
  have e3 : (3 : ℚ⟦X⟧) = C (3 : ℚ) := (map_ofNat C 3).symm
  have e4 : (4 : ℚ⟦X⟧) = C (4 : ℚ) := (map_ofNat C 4).symm
  have e2 : (2 : ℚ⟦X⟧) = C (2 : ℚ) := (map_ofNat C 2).symm
  have e : PowerSeries.mk OMA.f265035 * (1 - 3 * X + 4 * X ^ 2 - 3 * X ^ 3 + X ^ 4 : ℚ⟦X⟧) =
      PowerSeries.mk OMA.f265035 - C (3 : ℚ) * (PowerSeries.mk OMA.f265035 * X ^ 1)
        + C (4 : ℚ) * (PowerSeries.mk OMA.f265035 * X ^ 2)
        - C (3 : ℚ) * (PowerSeries.mk OMA.f265035 * X ^ 3)
        + PowerSeries.mk OMA.f265035 * X ^ 4 := by
    rw [← e3, ← e4]
    ring
  have eN : (1 + X ^ 2 + 2 * X ^ 5 - 2 * X ^ 6 + 2 * X ^ 7 - X ^ 8 : ℚ⟦X⟧) =
      1 + X ^ 2 + C (2 : ℚ) * X ^ 5 - C (2 : ℚ) * X ^ 6 + C (2 : ℚ) * X ^ 7 - X ^ 8 := by
    rw [← e2]
  rw [e, eN]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mk, coeff_mul_X_pow', coeff_one, coeff_X_pow]
  rcases Nat.lt_or_ge n 13 with hn | hn
  · interval_cases n <;> simp [OMA.f265035, A010892] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
    have s1 : m + 13 - 1 = m + 12 := by omega
    have s2 : m + 13 - 2 = m + 11 := by omega
    have s3 : m + 13 - 3 = m + 10 := by omega
    have s4 : m + 13 - 4 = m + 9 := by omega
    have t1 : 1 ≤ m + 13 := by omega
    have t2 : 2 ≤ m + 13 := by omega
    have t3 : 3 ≤ m + 13 := by omega
    have t4 : 4 ≤ m + 13 := by omega
    have t5 : 5 ≤ m + 13 := by omega
    have t6 : 6 ≤ m + 13 := by omega
    have t7 : 7 ≤ m + 13 := by omega
    have z5 : ¬ (m + 13 - 5 = 0) := by omega
    have z6 : ¬ (m + 13 - 6 = 0) := by omega
    have z7 : ¬ (m + 13 - 7 = 0) := by omega
    have z8 : ¬ (m + 13 = 8) := by omega
    simp only [t1, t2, t3, t4, t5, t6, t7, z5, z6, z7, z8, if_true, if_false, coeff_C]
    rw [s1, s2, s3, s4]
    rw [OMA.f265035_large _ (show 5 ≤ m + 13 by omega), OMA.f265035_large _ (show 5 ≤ m + 12 by omega),
      OMA.f265035_large _ (show 5 ≤ m + 11 by omega), OMA.f265035_large _ (show 5 ≤ m + 10 by omega),
      OMA.f265035_large _ (show 5 ≤ m + 9 by omega)]
    have r1 : A010892 (m + 12) =
        A010892 (m + 11) - A010892 (m + 10) :=
      OMA.A265035_rec (m + 10)
    have r2 : A010892 (m + 13) =
        A010892 (m + 12) - A010892 (m + 11) :=
      OMA.A265035_rec (m + 11)
    have r3 : A010892 (m + 14) =
        A010892 (m + 13) - A010892 (m + 12) :=
      OMA.A265035_rec (m + 12)
    have q1 : (A010892 (m + 12) : ℚ) =
        A010892 (m + 11) - A010892 (m + 10) := by
      rw [r1]; push_cast; ring
    have q2 : (A010892 (m + 13) : ℚ) =
        A010892 (m + 12) - A010892 (m + 11) := by
      rw [r2]; push_cast; ring
    have q3 : (A010892 (m + 14) : ℚ) =
        A010892 (m + 13) - A010892 (m + 12) := by
      rw [r3]; push_cast; ring
    rw [show m + 13 + 1 = m + 14 by omega, show m + 12 + 1 = m + 13 by omega,
      show m + 11 + 1 = m + 12 by omega, show m + 10 + 1 = m + 11 by omega,
      show m + 9 + 1 = m + 10 by omega]
    push_cast
    linear_combination (-1 : ℚ) * q3 + 2 * q2 - q1

theorem OMA.solution : type_of% @OMA.S_oeis_a265035.main := by
  intro n hn
  have hD : constantCoeff (1 - 3 * X + 4 * X ^ 2 - 3 * X ^ 3 + X ^ 4 : ℚ⟦X⟧) ≠ 0 := by simp
  have key : (1 + X ^ 2 + 2 * X ^ 5 - 2 * X ^ 6 + 2 * X ^ 7 - X ^ 8 : ℚ⟦X⟧) *
      (1 - 3 * X + 4 * X ^ 2 - 3 * X ^ 3 + X ^ 4)⁻¹ = PowerSeries.mk OMA.f265035 := by
    rw [← OMA.mk265035, mul_assoc, PowerSeries.mul_inv_cancel _ hD, mul_one]
  unfold a
  rw [key, coeff_mk, OMA.f265035_large n hn]
