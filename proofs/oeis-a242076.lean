import OMAStatements.S_oeis_a242076

-- k = 4t+2: Fermat factor mod 15 rules out j = 0 and j >= 2; for j = 1 the Aurifeuillean
-- factorization 4x^4+1 = (2x^2-2x+1)(2x^2+2x+1) with q prime forces t = 1.
theorem OMA.solution : type_of% @OMA.S_oeis_a242076.main := fun k => ⟨fun ⟨⟨j, q, hq, he⟩, h2, h4⟩ => by
  obtain ⟨t, rfl⟩ : ∃ t, k = 4 * t + 2 := ⟨k / 4, by omega⟩
  have h n : 2 ^ (n * 4) % 15 = 1 := by rw [pow_mul', Nat.pow_mod]; norm_num
  have : 2 ^ (4 * t + 2) = 2 ^ (t * 4) * 4 := by ring
  have := h t
  have := hq.two_le
  rcases j with _ | _ | i
  · norm_num at he; omega
  · rcases t with _ | _ | s
    · norm_num at he; omega
    · rfl
    · obtain ⟨w, hw⟩ := Nat.exists_eq_add_one_of_ne_zero (pow_ne_zero s two_ne_zero)
      have : (32*w^2+56*w+25) * (32*w^2+72*w+41) = q * 5 := by
        rw [show 2 ^ (4 * (s + 1 + 1) + 2) = 1024 * (2 ^ s) ^ 4 by ring, hw] at he; norm_num at he; linarith
      rcases hq.dvd_mul.1 ⟨5, this⟩ with h | h <;> nlinarith [Nat.le_of_dvd (by positivity) h]
  · rw [show 2 ^ 2 ^ (i + 1 + 1) = 2 ^ (2 ^ i * 4) by ring] at he
    have := h (2 ^ i)
    rcases Nat.prime_five.dvd_mul.1 (by omega : 5 ∣ (2 ^ (2 ^ i * 4) + 1) * q) with h5 | h5
    · omega
    · obtain _ | rfl := hq.eq_one_or_self_of_dvd 5 h5 <;> omega,
  fun h => h ▸ ⟨⟨1, 13, by norm_num, rfl⟩, by decide⟩⟩
