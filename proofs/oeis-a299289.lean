import OMAStatements.S_oeis_a299289

open OMA.S_oeis_a299289 PowerSeries

private theorem layers (r m : ℕ) :
    interiorLayers r m = 4 * (r : ℚ) * m - (m : ℚ) * ((m : ℚ) + 1) := by
  unfold interiorLayers
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private theorem shellOdd (t : ℕ) :
    shell (2 * t + 1) = (13 * ((2 * t + 1 : ℕ) : ℚ) ^ 2 + 3) / 2 := by
  have h₁ : (2 * t + 1) / 2 = t := by omega
  have h₂ : (2 * t + 2) / 2 = t + 1 := by omega
  rw [shell, layers, h₁, h₂]
  push_cast
  ring

private theorem shellEven (t : ℕ) :
    shell (2 * t + 1 + 1) = (13 * ((2 * t + 1 + 1 : ℕ) : ℚ) ^ 2 + 4) / 2 := by
  have h₁ : (2 * t + 1 + 1) / 2 = t + 1 := by omega
  have h₂ : (2 * t + 1 + 2) / 2 = t + 1 := by omega
  rw [shell, layers, h₁, h₂]
  push_cast
  ring

private theorem evenForm (n : ℕ) (hn : 0 < n) (h : Even n) :
    shell n = (13 * (n : ℚ) ^ 2 + 4) / 2 := by
  obtain ⟨t, ht⟩ := h
  have he : n = 2 * (t - 1) + 1 + 1 := by omega
  rw [he]
  exact shellEven (t - 1)

private theorem oddForm (n : ℕ) (h : Odd n) :
    shell n = (13 * (n : ℚ) ^ 2 + 3) / 2 := by
  obtain ⟨t, ht⟩ := h
  have he : n = 2 * t + 1 := by omega
  rw [he]
  exact shellOdd t

private theorem recurrence (m : ℕ) :
    shell (m + 5) = 2 * shell (m + 4) - 2 * shell (m + 2) + shell (m + 1) := by
  obtain ⟨t, ht⟩ | ⟨t, ht⟩ := Nat.even_or_odd m
  · rw [oddForm (m+5) ⟨t+2, by omega⟩, evenForm (m+4) (by omega) ⟨t+2, by omega⟩,
      evenForm (m+2) (by omega) ⟨t+1, by omega⟩, oddForm (m+1) ⟨t, by omega⟩]
    push_cast
    ring
  · rw [evenForm (m+5) (by omega) ⟨t+3, by omega⟩, oddForm (m+4) ⟨t+2, by omega⟩,
      oddForm (m+2) ⟨t+1, by omega⟩, evenForm (m+1) (by omega) ⟨t+1, by omega⟩]
    push_cast
    ring

private theorem coeff_shift (f : ℕ → ℚ) (c : ℚ) (k n : ℕ) :
    coeff n (mk f * (C c * X ^ k)) = if k ≤ n then c * f (n - k) else 0 := by
  rw [mul_left_comm, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> simp

private theorem coeff_monomial (c : ℚ) (k n : ℕ) :
    coeff n (C c * X ^ k : PowerSeries ℚ) = if n = k then c else 0 := by
  rw [coeff_C_mul, coeff_X_pow]
  split_ifs <;> simp

theorem OMA.solution : type_of% @OMA.S_oeis_a299289.main := by
  refine ⟨?_, evenForm, oddForm, ?_⟩
  · show PowerSeries.mk shell * ((1 - (X : PowerSeries ℚ)) ^ 3 * (1 + X)) =
        1 + 6 * X + 12 * X ^ 2 + 6 * X ^ 3 + X ^ 4
    have hp : ((1 - X) ^ 3 * (1 + X) : PowerSeries ℚ) =
        C 1 * X ^ 0 + C (-2) * X ^ 1 + C 2 * X ^ 3 + C (-1) * X ^ 4 := by
      simp only [map_neg, map_ofNat, map_one]
      ring
    have hq : (1 + 6 * X + 12 * X ^ 2 + 6 * X ^ 3 + X ^ 4 : PowerSeries ℚ) =
        C 1 * X ^ 0 + C 6 * X ^ 1 + C 12 * X ^ 2 + C 6 * X ^ 3 + C 1 * X ^ 4 := by
      simp only [map_ofNat, map_one]
      ring
    rw [hp, hq]
    ext n
    simp only [mul_add, map_add, coeff_shift, coeff_monomial]
    by_cases hn : n < 5
    · interval_cases n <;> decide +kernel
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 5 := ⟨n - 5, by omega⟩
      have h0 : 0 ≤ m + 5 := by omega
      have h1 : 1 ≤ m + 5 := by omega
      have h3 : 3 ≤ m + 5 := by omega
      have h4 : 4 ≤ m + 5 := by omega
      have n0 : m + 5 ≠ 0 := by omega
      have n1 : m + 5 ≠ 1 := by omega
      have n2 : m + 5 ≠ 2 := by omega
      have n3 : m + 5 ≠ 3 := by omega
      have n4 : m + 5 ≠ 4 := by omega
      have e1 : m + 5 - 1 = m + 4 := by omega
      have e3 : m + 5 - 3 = m + 2 := by omega
      have e4 : m + 5 - 4 = m + 1 := by omega
      rw [if_pos h0, if_pos h1, if_pos h3, if_pos h4, if_neg n0, if_neg n1, if_neg n2,
        if_neg n3, if_neg n4, Nat.sub_zero, e1, e3, e4, recurrence m]
      ring
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 5 := ⟨n - 5, by omega⟩
    simpa only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 3 = m + 2 by omega,
      show m + 5 - 4 = m + 1 by omega] using recurrence m