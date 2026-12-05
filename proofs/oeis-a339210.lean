import OMAStatements.S_oeis_a339210

-- Credit: ＠zanperko (Žan Perko), shorter proof

open Finset
theorem OMA.solution : type_of% @OMA.S_oeis_a339210.main := by
  intro p r _
  have h := r.eq_one_or_self_of_dvd
  have := h 2
  have := h 3
  obtain ⟨c, t, u⟩ : ∃ (c : ℕ) (t : ℤ), 6 * t - 1 = p ∧ t = c ∨ 6 * t - 1 = -p ∧ t = -c :=
    ⟨(p + 1) / 6, if p % 3 = 2 then (p + 1) / 6 else -(p / 6), by split_ifs <;> omega⟩
  have H : 2 * t * (3 * (2 * t) - 1) = 2 * (p * c : ℕ) := by
    obtain ⟨h, rfl⟩ | ⟨h, rfl⟩ := u <;> push_cast <;> nlinarith
  obtain ⟨_, _⟩ : -(c : ℤ) ≤ t ∧ t ≤ c := by omega
  refine (sum_sigma' ..).trans ((sum_eq_add_of_mem ⟨0, 0⟩ ⟨c, 2 * t⟩ (by simp) ?_ (by simp; omega) ?_).trans ?_)
  · simp
    exact ⟨by omega, by nlinarith, by nlinarith⟩
  · rintro ⟨k, j⟩ m n
    simp at m n
    refine if_neg fun e => ?_
    push_cast at e
    have : 2 * (k : ℤ) ≤ p + 1 := by omega
    have : -2 * (p : ℤ) < 3 * j - 1 := by nlinarith
    have : 3 * j - 1 < 2 * p := by nlinarith
    obtain h | ⟨q, w⟩ := Int.Prime.dvd_mul' r (⟨2 * k, by linarith⟩ : (p : ℤ) ∣ j * (3 * j - 1))
    · obtain rfl := Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 (by omega))
      simp at e
      omega
    · have : -2 < q := by nlinarith
      have : q < 2 := by nlinarith
      have : q * j = 2 * k := mul_left_cancel₀ (by omega : (p : ℤ) ≠ 0) (by linear_combination e - j * w)
      interval_cases q <;> omega
  · simp [H, Int.natAbs_mul, pow_mul]
