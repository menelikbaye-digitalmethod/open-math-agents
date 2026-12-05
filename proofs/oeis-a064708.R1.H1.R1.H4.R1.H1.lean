import OMAReductions.R_oeis_a064708_R1_H1_R1_H4_R1

-- Step oeis-a064708.R1.H1.R1.H4.R1.H1: hypothesis H1 of reduction oeis-a064708.R1.H1.R1.H4.R1

/-! (a) 3^e = (2x-1)(2x+1): both factors exceed 1, so both are multiples of 3, yet they differ by 2. (b) 2^e + 1 is 1 mod 4 for e >= 2, while 3x^2 is 0 or 3 mod 4. -/

theorem OMA.three_dvd_of_dvd_three_pow {n e : ℕ} (hn : n ∣ 3 ^ e) (h1 : n ≠ 1) : 3 ∣ n := by
  obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 hn
  rcases Nat.eq_zero_or_pos i with hi | hi
  · subst hi; simp at h1
  · exact dvd_pow_self 3 (Nat.pos_iff_ne_zero.mp hi)

theorem OMA.solution : OMA.R_oeis_a064708_R1_H1_R1_H4_R1.H1 := by
  intro e x he hx
  constructor
  · intro h
    obtain ⟨z, rfl⟩ : ∃ z, x = z + 2 := ⟨x - 2, by omega⟩
    have hf : 3 ^ e = (2 * z + 3) * (2 * z + 5) := by
      have : 3 ^ e + 1 = (2 * z + 3) * (2 * z + 5) + 1 := by rw [h]; ring
      omega
    have h3 : 3 ∣ 2 * z + 3 :=
      OMA.three_dvd_of_dvd_three_pow (Dvd.intro _ hf.symm) (by omega)
    have h5 : 3 ∣ 2 * z + 5 :=
      OMA.three_dvd_of_dvd_three_pow (Dvd.intro_left _ hf.symm) (by omega)
    omega
  · intro h
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 2 := ⟨e - 2, by omega⟩
    have hp : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
    have hsq : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
      have : x % 4 < 4 := Nat.mod_lt _ (by norm_num)
      rw [Nat.pow_mod]
      interval_cases (x % 4) <;> simp
    rw [hp] at h
    generalize 2 ^ k = a at h
    generalize x ^ 2 = b at h hsq
    omega
