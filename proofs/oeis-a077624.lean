import OMAStatements.S_oeis_a077624

-- If 2 ^ n + 1 = (m + 1) ^ 2 then 2 ^ n = m * (m + 2), so m = 2 ^ a and m + 2 = 2 ^ b.
-- From 2 ^ a + 2 = 2 ^ b we get a = 1, hence 2 ^ n = 8.
theorem OMA.solution : type_of% @OMA.S_oeis_a077624.main := by
  refine fun n => ⟨fun ⟨m, h⟩ => ?_, by rintro rfl; exact ⟨3, rfl⟩⟩
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; simp at h)
  have e : 2 ^ n = m * (m + 2) := by linarith
  obtain ⟨a, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro _ e.symm)
  obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro_left _ e.symm)
  have : a = 1 := by
    rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> simp [pow_succ] at hb ⊢ <;> omega
  subst this
  exact Nat.pow_right_injective (le_refl 2) (e.trans (by norm_num))
