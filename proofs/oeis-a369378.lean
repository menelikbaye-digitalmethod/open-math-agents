import OMAStatements.S_oeis_a369378

private lemma two_pow_mod (j : ℕ) : (2 : ZMod (2 ^ (2 ^ j) + 1)) ^ (2 ^ j) = -1 := by
  have h : ((2 ^ (2 ^ j) + 1 : ℕ) : ZMod (2 ^ (2 ^ j) + 1)) = 0 := ZMod.natCast_self _
  push_cast at h
  linear_combination h

theorem OMA.solution : type_of% @OMA.S_oeis_a369378.main := by
  intro n hn k hk hp
  have h4 : 2 ^ 2 ≤ 2 ^ 2 ^ n :=
    Nat.pow_le_pow_right two_pos (by simpa using Nat.pow_le_pow_right two_pos hn)
  rw [pow_succ] at hp
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [pow_zero, Nat.sub_add_cancel (by omega)] at hp
    rcases hp.eq_one_or_self_of_dvd 2 (dvd_mul_left _ _) with h | h <;> omega
  · obtain ⟨j, t, ht, hkt⟩ := Nat.exists_eq_two_pow_mul_odd (n := k) (by omega)
    have hjn : j < n := (Nat.pow_lt_pow_iff_right (by norm_num)).mp
      (lt_of_le_of_lt (by rw [hkt]; exact Nat.le_mul_of_pos_right _ ht.pos) hk)
    have hdvd : 2 ^ 2 ^ j + 1 ∣ 2 ^ 2 ^ n * 2 - 1 + 2 ^ k := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_sub (by omega)]
      push_cast
      have hm := two_pow_mod j
      obtain ⟨s, rfl⟩ := ht
      have h1 : (2 : ZMod (2 ^ 2 ^ j + 1)) ^ k = -1 := by
        rw [hkt, pow_mul, hm, pow_succ, pow_mul]; simp
      have h2 : (2 : ZMod (2 ^ 2 ^ j + 1)) ^ 2 ^ n * 2 = 2 := by
        have : 2 ^ n = 2 ^ j * (2 * 2 ^ (n - j - 1)) := by
          rw [← pow_succ', ← pow_add]; congr 1; omega
        rw [this, pow_mul, hm, pow_mul]; simp
      rw [h1, h2]; ring
    have := Nat.pow_le_pow_right (two_pos (α := ℕ)) (Nat.pow_le_pow_right two_pos hjn.le)
    have := @Nat.one_le_two_pow (2 ^ j)
    have := @Nat.one_le_two_pow k
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h | h <;> omega
