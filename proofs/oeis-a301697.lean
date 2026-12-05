import OMAStatements.S_oeis_a301697
import Mathlib

/-!
# A301697: the closed form follows from the generating function

Write the g.f. as `N / D`. Let `f 0 = 1` and `f n = (32 n - 3 A010892 (n - 1) + A049347 (n - 1)) / 6`
for `n ≥ 1`. Comparing coefficients shows `(∑ f n x^n) * D = N`, so `f` is the coefficient
sequence of `N / D`. For large `n` the comparison uses `A (k + 2) = A (k + 1) - A k` for the
period-6 sequence `A010892` and `B (k + 2) = - B (k + 1) - B k` for the period-3 sequence `A049347`.
-/

open PowerSeries

theorem OMA.A301697_rec6 (k : ℕ) : OMA.S_oeis_a301697.A010892 (k + 2) =
    OMA.S_oeis_a301697.A010892 (k + 1) - OMA.S_oeis_a301697.A010892 k := by
  unfold OMA.S_oeis_a301697.A010892
  have h := Nat.mod_lt k (show 0 < 6 by norm_num)
  have h1 : (k + 1) % 6 = (k % 6 + 1) % 6 := by omega
  have h2 : (k + 2) % 6 = (k % 6 + 2) % 6 := by omega
  rw [h1, h2]
  generalize k % 6 = r at h
  interval_cases r <;> simp

theorem OMA.A301697_rec3 (k : ℕ) : OMA.S_oeis_a301697.A049347 (k + 2) =
    - OMA.S_oeis_a301697.A049347 (k + 1) - OMA.S_oeis_a301697.A049347 k := by
  unfold OMA.S_oeis_a301697.A049347
  have h := Nat.mod_lt k (show 0 < 3 by norm_num)
  have h1 : (k + 1) % 3 = (k % 3 + 1) % 3 := by omega
  have h2 : (k + 2) % 3 = (k % 3 + 2) % 3 := by omega
  rw [h1, h2]
  generalize k % 3 = r at h
  interval_cases r <;> simp

/-- The coefficient sequence: the constant term, then the closed form. -/
def OMA.f301697 (n : ℕ) : ℚ :=
  if n = 0 then 1
  else (32 * (n : ℚ) - 3 * (OMA.S_oeis_a301697.A010892 (n - 1) : ℚ)
    + (OMA.S_oeis_a301697.A049347 (n - 1) : ℚ)) / 6

theorem OMA.f301697_large (n : ℕ) (h : 1 ≤ n) :
    OMA.f301697 n = (32 * (n : ℚ) - 3 * (OMA.S_oeis_a301697.A010892 (n - 1) : ℚ)
      + (OMA.S_oeis_a301697.A049347 (n - 1) : ℚ)) / 6 := by
  unfold OMA.f301697
  rw [if_neg (by omega)]

theorem OMA.mk301697 :
    PowerSeries.mk OMA.f301697 *
        (X ^ 6 - 2 * X ^ 5 + 2 * X ^ 4 - 2 * X ^ 3 + 2 * X ^ 2 - 2 * X + 1 : ℚ⟦X⟧) =
      (X ^ 6 + 3 * X ^ 5 + 2 * X ^ 4 + 4 * X ^ 3 + 2 * X ^ 2 + 3 * X + 1 : ℚ⟦X⟧) := by
  have e3 : (3 : ℚ⟦X⟧) = C (3 : ℚ) := (map_ofNat C 3).symm
  have e4 : (4 : ℚ⟦X⟧) = C (4 : ℚ) := (map_ofNat C 4).symm
  have e2 : (2 : ℚ⟦X⟧) = C (2 : ℚ) := (map_ofNat C 2).symm
  have e : PowerSeries.mk OMA.f301697 *
        (X ^ 6 - 2 * X ^ 5 + 2 * X ^ 4 - 2 * X ^ 3 + 2 * X ^ 2 - 2 * X + 1 : ℚ⟦X⟧) =
      PowerSeries.mk OMA.f301697 * X ^ 6 - C (2 : ℚ) * (PowerSeries.mk OMA.f301697 * X ^ 5)
        + C (2 : ℚ) * (PowerSeries.mk OMA.f301697 * X ^ 4)
        - C (2 : ℚ) * (PowerSeries.mk OMA.f301697 * X ^ 3)
        + C (2 : ℚ) * (PowerSeries.mk OMA.f301697 * X ^ 2)
        - C (2 : ℚ) * (PowerSeries.mk OMA.f301697 * X ^ 1)
        + PowerSeries.mk OMA.f301697 := by
    rw [← e2]
    ring
  have eN : (X ^ 6 + 3 * X ^ 5 + 2 * X ^ 4 + 4 * X ^ 3 + 2 * X ^ 2 + 3 * X + 1 : ℚ⟦X⟧) =
      X ^ 6 + C (3 : ℚ) * X ^ 5 + C (2 : ℚ) * X ^ 4 + C (4 : ℚ) * X ^ 3 + C (2 : ℚ) * X ^ 2
        + C (3 : ℚ) * X ^ 1 + 1 := by
    rw [← e2, ← e3, ← e4]
    ring
  rw [e, eN]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mk, coeff_mul_X_pow', coeff_one, coeff_X_pow,
    coeff_C]
  rcases Nat.lt_or_ge n 13 with hn | hn
  · interval_cases n <;>
      simp [OMA.f301697, OMA.S_oeis_a301697.A010892, OMA.S_oeis_a301697.A049347] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
    have s1 : m + 13 - 1 = m + 12 := by omega
    have s2 : m + 13 - 2 = m + 11 := by omega
    have s3 : m + 13 - 3 = m + 10 := by omega
    have s4 : m + 13 - 4 = m + 9 := by omega
    have s5 : m + 13 - 5 = m + 8 := by omega
    have s6 : m + 13 - 6 = m + 7 := by omega
    have t1 : 1 ≤ m + 13 := by omega
    have t2 : 2 ≤ m + 13 := by omega
    have t3 : 3 ≤ m + 13 := by omega
    have t4 : 4 ≤ m + 13 := by omega
    have t5 : 5 ≤ m + 13 := by omega
    have t6 : 6 ≤ m + 13 := by omega
    have z0 : ¬ (m + 13 = 0) := by omega
    have z6 : ¬ (m + 13 = 6) := by omega
    have y1 : ¬ (m + 12 = 0) := by omega
    have y2 : ¬ (m + 11 = 0) := by omega
    have y3 : ¬ (m + 10 = 0) := by omega
    have y4 : ¬ (m + 9 = 0) := by omega
    have y5 : ¬ (m + 8 = 0) := by omega
    simp only [s1, s2, s3, s4, s5, s6, t1, t2, t3, t4, t5, t6, z0, z6, y1, y2, y3, y4, y5,
      if_true, if_false]
    rw [OMA.f301697_large _ (show 1 ≤ m + 13 by omega), OMA.f301697_large _ (show 1 ≤ m + 12 by omega),
      OMA.f301697_large _ (show 1 ≤ m + 11 by omega), OMA.f301697_large _ (show 1 ≤ m + 10 by omega),
      OMA.f301697_large _ (show 1 ≤ m + 9 by omega), OMA.f301697_large _ (show 1 ≤ m + 8 by omega),
      OMA.f301697_large _ (show 1 ≤ m + 7 by omega)]
    rw [show m + 13 - 1 = m + 12 by omega, show m + 12 - 1 = m + 11 by omega,
      show m + 11 - 1 = m + 10 by omega, show m + 10 - 1 = m + 9 by omega,
      show m + 9 - 1 = m + 8 by omega, show m + 8 - 1 = m + 7 by omega,
      show m + 7 - 1 = m + 6 by omega]
    have a6 : OMA.S_oeis_a301697.A010892 (m + 8) =
        OMA.S_oeis_a301697.A010892 (m + 7) - OMA.S_oeis_a301697.A010892 (m + 6) :=
      OMA.A301697_rec6 (m + 6)
    have a7 : OMA.S_oeis_a301697.A010892 (m + 9) =
        OMA.S_oeis_a301697.A010892 (m + 8) - OMA.S_oeis_a301697.A010892 (m + 7) :=
      OMA.A301697_rec6 (m + 7)
    have a9 : OMA.S_oeis_a301697.A010892 (m + 11) =
        OMA.S_oeis_a301697.A010892 (m + 10) - OMA.S_oeis_a301697.A010892 (m + 9) :=
      OMA.A301697_rec6 (m + 9)
    have a10 : OMA.S_oeis_a301697.A010892 (m + 12) =
        OMA.S_oeis_a301697.A010892 (m + 11) - OMA.S_oeis_a301697.A010892 (m + 10) :=
      OMA.A301697_rec6 (m + 10)
    have b6 : OMA.S_oeis_a301697.A049347 (m + 8) =
        - OMA.S_oeis_a301697.A049347 (m + 7) - OMA.S_oeis_a301697.A049347 (m + 6) :=
      OMA.A301697_rec3 (m + 6)
    have b7 : OMA.S_oeis_a301697.A049347 (m + 9) =
        - OMA.S_oeis_a301697.A049347 (m + 8) - OMA.S_oeis_a301697.A049347 (m + 7) :=
      OMA.A301697_rec3 (m + 7)
    have b8 : OMA.S_oeis_a301697.A049347 (m + 10) =
        - OMA.S_oeis_a301697.A049347 (m + 9) - OMA.S_oeis_a301697.A049347 (m + 8) :=
      OMA.A301697_rec3 (m + 8)
    have b9 : OMA.S_oeis_a301697.A049347 (m + 11) =
        - OMA.S_oeis_a301697.A049347 (m + 10) - OMA.S_oeis_a301697.A049347 (m + 9) :=
      OMA.A301697_rec3 (m + 9)
    have b10 : OMA.S_oeis_a301697.A049347 (m + 12) =
        - OMA.S_oeis_a301697.A049347 (m + 11) - OMA.S_oeis_a301697.A049347 (m + 10) :=
      OMA.A301697_rec3 (m + 10)
    have qa6 : (OMA.S_oeis_a301697.A010892 (m + 8) : ℚ) =
        OMA.S_oeis_a301697.A010892 (m + 7) - OMA.S_oeis_a301697.A010892 (m + 6) := by
      rw [a6]; push_cast; ring
    have qa7 : (OMA.S_oeis_a301697.A010892 (m + 9) : ℚ) =
        OMA.S_oeis_a301697.A010892 (m + 8) - OMA.S_oeis_a301697.A010892 (m + 7) := by
      rw [a7]; push_cast; ring
    have qa9 : (OMA.S_oeis_a301697.A010892 (m + 11) : ℚ) =
        OMA.S_oeis_a301697.A010892 (m + 10) - OMA.S_oeis_a301697.A010892 (m + 9) := by
      rw [a9]; push_cast; ring
    have qa10 : (OMA.S_oeis_a301697.A010892 (m + 12) : ℚ) =
        OMA.S_oeis_a301697.A010892 (m + 11) - OMA.S_oeis_a301697.A010892 (m + 10) := by
      rw [a10]; push_cast; ring
    have qb6 : (OMA.S_oeis_a301697.A049347 (m + 8) : ℚ) =
        - OMA.S_oeis_a301697.A049347 (m + 7) - OMA.S_oeis_a301697.A049347 (m + 6) := by
      rw [b6]; push_cast; ring
    have qb7 : (OMA.S_oeis_a301697.A049347 (m + 9) : ℚ) =
        - OMA.S_oeis_a301697.A049347 (m + 8) - OMA.S_oeis_a301697.A049347 (m + 7) := by
      rw [b7]; push_cast; ring
    have qb8 : (OMA.S_oeis_a301697.A049347 (m + 10) : ℚ) =
        - OMA.S_oeis_a301697.A049347 (m + 9) - OMA.S_oeis_a301697.A049347 (m + 8) := by
      rw [b8]; push_cast; ring
    have qb9 : (OMA.S_oeis_a301697.A049347 (m + 11) : ℚ) =
        - OMA.S_oeis_a301697.A049347 (m + 10) - OMA.S_oeis_a301697.A049347 (m + 9) := by
      rw [b9]; push_cast; ring
    have qb10 : (OMA.S_oeis_a301697.A049347 (m + 12) : ℚ) =
        - OMA.S_oeis_a301697.A049347 (m + 11) - OMA.S_oeis_a301697.A049347 (m + 10) := by
      rw [b10]; push_cast; ring
    push_cast
    linear_combination (-1 / 2 : ℚ) * (qa10 - qa9 - qa7 + qa6)
      + (1 / 6 : ℚ) * (qb10 - 3 * qb9 + 4 * qb8 - 3 * qb7 + qb6)

theorem OMA.solution : type_of% @OMA.S_oeis_a301697.main := by
  intro n hn
  have hD : constantCoeff
      (X ^ 6 - 2 * X ^ 5 + 2 * X ^ 4 - 2 * X ^ 3 + 2 * X ^ 2 - 2 * X + 1 : ℚ⟦X⟧) ≠ 0 := by simp
  have key : (X ^ 6 + 3 * X ^ 5 + 2 * X ^ 4 + 4 * X ^ 3 + 2 * X ^ 2 + 3 * X + 1 : ℚ⟦X⟧) *
      (X ^ 6 - 2 * X ^ 5 + 2 * X ^ 4 - 2 * X ^ 3 + 2 * X ^ 2 - 2 * X + 1)⁻¹ =
        PowerSeries.mk OMA.f301697 := by
    rw [← OMA.mk301697, mul_assoc, PowerSeries.mul_inv_cancel _ hD, mul_one]
  unfold OMA.S_oeis_a301697.a
  rw [key, coeff_mk, OMA.f301697_large n hn]
  ring
