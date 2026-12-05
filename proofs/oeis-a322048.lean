import OMAStatements.S_oeis_a322048

open OMA.S_oeis_a322048 PowerSeries

private lemma coeff_X_pow_mul_eq (f : PowerSeries ℤ) :
    ∀ k n : ℕ, PowerSeries.coeff n (X ^ k * f) = if k ≤ n then PowerSeries.coeff (n - k) f else 0 := by
  intro k
  induction k with
  | zero => intro n; simp
  | succ k ih =>
    intro n
    rw [pow_succ', mul_assoc]
    cases n with
    | zero => simp
    | succ n =>
      rw [coeff_succ_X_mul, ih n]
      by_cases h : k ≤ n
      · have h1 : k + 1 ≤ n + 1 := by omega
        have h2 : n + 1 - (k + 1) = n - k := by omega
        simp [h, h1, h2]
      · have h1 : ¬ (k + 1 ≤ n + 1) := by omega
        simp [h, h1]

theorem OMA.solution : type_of% @OMA.S_oeis_a322048.main := by
  set F : PowerSeries ℤ := PowerSeries.mk a
  have hLHS : F * ((1 - X) * (1 - 2 * X)) =
      F - C 3 * (X ^ 1 * F) + C 2 * (X ^ 2 * F) := by
    have h2 : (2 : PowerSeries ℤ) = C 2 := by simp
    have h3 : (3 : PowerSeries ℤ) = C 3 := by simp
    rw [← h2, ← h3]; ring
  have hRHS : (X * (6 * X ^ 4 + 2 * X ^ 2 + 2 * X + 1) : PowerSeries ℤ) =
      C 6 * (X ^ 5 * 1) + C 2 * (X ^ 3 * 1) + C 2 * (X ^ 2 * 1) + X ^ 1 * 1 := by
    have h2 : (2 : PowerSeries ℤ) = C 2 := by simp
    have h6 : (6 : PowerSeries ℤ) = C 6 := by simp
    rw [← h2, ← h6]; ring
  rw [hLHS, hRHS]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul_eq, F, coeff_mk, coeff_one]
  rcases n with _ | _ | _ | _ | _ | _ | n
  · simp [a]
  · simp [a]
  · simp [a]
  · simp [a]
  · simp [a]
  · simp [a]
  · simp only [show 1 ≤ n + 6 by omega, show 2 ≤ n + 6 by omega, show 5 ≤ n + 6 by omega,
      show 3 ≤ n + 6 by omega, ↓reduceIte,
      show n + 6 - 1 = n + 5 by omega, show n + 6 - 2 = n + 4 by omega,
      show n + 6 - 5 = n + 1 by omega, show n + 6 - 3 = n + 3 by omega,
      Nat.add_eq_zero_iff, one_ne_zero, OfNat.ofNat_ne_zero, and_false, mul_zero, add_zero]
    have h1 : a (n + 6) = 2 * a (n + 5) + 11 := rfl
    have h2 : a (n + 5) = 2 * a (n + 4) + 11 := rfl
    linarith
