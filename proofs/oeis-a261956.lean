import OMAStatements.S_oeis_a261956

open OMA.S_oeis_a261956 PowerSeries

private theorem step_eq (n : ℕ) (hn : 6 ≤ n) :
    a (n) = a (n-2) + inc (n) := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, n = k+6 := ⟨n-6, by omega⟩
  rw [a, show k+6-2 = k+4 by omega]

private theorem recurrent (n : ℕ) (hn : 13 < n) :
    a (n) = a (n-2) + a (n-8) - a (n-10) := by
  have h8 : n % 8 = (n-8)%8 := by omega
  have h2 : n % 2 = (n-8)%2 := by omega
  have hinc : inc n = inc (n-8) := by unfold inc; rw [h8,h2]
  have h := step_eq n (by omega)
  have h' := step_eq (n-8) (by omega)
  rw [show n-8-2 = n-10 by omega, ← hinc] at h'
  omega

private theorem series_eq :
    PowerSeries.mk a *
      ((X - 1)^2 * (X + 1)^2 * (X^2+1) * (X^4+1)) =
    -(9 * X ^ 13 + 9 * X ^ 12 - 12 * X ^ 11 - 13 * X ^ 10 - 12 * X ^ 9 - 5 * X ^ 8 -
        3 * X ^ 7 - 3 * X ^ 6 - 9 * X ^ 5 - 6 * X ^ 4 - 6 * X ^ 3 - 5 * X ^ 2 - 3 * X - 1) := by
  have den : ((X - 1)^2 * (X + 1)^2 * (X^2+1) * (X^4+1) : PowerSeries ℤ) =
      1 - X^2 - X^8 + X^10 := by ring
  have num : (-(9 * X ^ 13 + 9 * X ^ 12 - 12 * X ^ 11 - 13 * X ^ 10 - 12 * X ^ 9 - 5 * X ^ 8 -
        3 * X ^ 7 - 3 * X ^ 6 - 9 * X ^ 5 - 6 * X ^ 4 - 6 * X ^ 3 - 5 * X ^ 2 - 3 * X - 1) : PowerSeries ℤ) =
    C (1 : ℤ) * (X : PowerSeries ℤ)^0 + C (3 : ℤ) * (X : PowerSeries ℤ)^1 + C (5 : ℤ) * (X : PowerSeries ℤ)^2 + C (6 : ℤ) * (X : PowerSeries ℤ)^3 + C (6 : ℤ) * (X : PowerSeries ℤ)^4 + C (9 : ℤ) * (X : PowerSeries ℤ)^5 + C (3 : ℤ) * (X : PowerSeries ℤ)^6 + C (3 : ℤ) * (X : PowerSeries ℤ)^7 + C (5 : ℤ) * (X : PowerSeries ℤ)^8 + C (12 : ℤ) * (X : PowerSeries ℤ)^9 + C (13 : ℤ) * (X : PowerSeries ℤ)^10 + C (12 : ℤ) * (X : PowerSeries ℤ)^11 + C (-9 : ℤ) * (X : PowerSeries ℤ)^12 + C (-9 : ℤ) * (X : PowerSeries ℤ)^13 := by simp; ring
  rw [den,num]
  refine PowerSeries.ext fun n => ?_
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, coeff_mul_X_pow', coeff_mk, coeff_C]
  by_cases h : n ≤ 13
  · interval_cases n <;> norm_num [a, inc]
  · have hr := recurrent n (by omega)
    have h2 : 2 ≤ n := by omega
    have h8 : 8 ≤ n := by omega
    have h10 : 10 ≤ n := by omega
    simp only [if_pos h2, if_pos h8, if_pos h10]
    have hb : ∀ k ≤ 13, n-k ≠ 0 := by omega
    simp (disch := omega) only [hb, if_false, add_zero, if_pos]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a261956.main := by
  exact ⟨series_eq, recurrent⟩