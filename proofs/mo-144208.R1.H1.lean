import OMAReductions.R_mo_144208_R1

theorem OMA.solution : OMA.R_mo_144208_R1.H1 := by
  have E (P b : ℕ) : ∃ t, (1 + P) ^ b = 1 + b * P + t * P ^ 2 := b.rec ⟨0, by simp⟩ fun b ⟨t, q⟩ => ⟨b + t * (1 + P), by simp [pow_succ, q]; ring⟩
  rintro (_ | d) b c a s - h
  · omega
  obtain ⟨t, q⟩ := E (2 ^ (d + 1)) b
  have p : 1 < 2 ^ (d + 1) := Nat.one_lt_two_pow (by omega)
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt ((Nat.pow_lt_pow_iff_right one_lt_two).1 (by nlinarith : 2 ^ (d + 1) < 2 ^ c))
  have : b + t * 2 ^ (d + 1) = 2 ^ (e + 1) := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt p) (by rw [← pow_add, ← add_assoc]; linarith)
  obtain ⟨m, rfl⟩ : ∃ m, b = 2 * m := ⟨b / 2, by rw [pow_succ, pow_succ, ← mul_assoc] at this; omega⟩
  have k := Nat.le_self_pow (by omega : m ≠ 0) (1 + 2 ^ (d + 1))
  obtain ⟨z, y⟩ := Nat.exists_eq_add_of_le' ((Nat.le_add_right 1 _).trans k)
  rw [pow_mul', y] at h
  have g : z * (z + 2) = 2 ^ (d + 1 + e + 1) := by nlinarith
  obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro _ g)
  obtain ⟨j, -, l⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro_left _ g)
  rcases i with _ | _ | i
  · omega
  · obtain rfl : d = 0 := Nat.succ_injective (Nat.pow_right_injective le_rfl (by omega : 2 ^ (d + 1) = 2 ^ 1))
    simp_all [Nat.pow_eq_self_iff]
    have : 1 + e + 1 = 3 := Nat.pow_right_injective le_rfl g.symm; omega
  · rcases j with _ | _ | j <;> simp [pow_succ] at l; omega
