import OMAStatements.S_oeis_a226677

open OMA.S_oeis_a226677

lemma iter (n : ℕ) (k : ℤ) (hk : Odd k) :
    ∀ i j : ℕ, i + j = n → (T k)^[i] (k + 2 ^ n) = k + 3 ^ i * 2 ^ j := by
  intro i
  induction i with
  | zero => intro j hj; subst hj; simp
  | succ i ih =>
    intro j hj
    rw [Function.iterate_succ_apply', ih (j + 1) (by omega), T,
      if_neg (Int.not_even_iff_odd.2 (hk.add_even ⟨3 ^ i * 2 ^ j, by ring⟩)),
      show 3 * (k + 3 ^ i * 2 ^ (j + 1)) - k = 2 * (k + 3 ^ (i + 1) * 2 ^ j) by ring,
      Int.mul_ediv_cancel_left _ two_ne_zero]

lemma hlt' : ∀ m : ℕ, (2 : ℤ) ^ (m + 2 + 1) < 3 ^ (m + 2)
  | 0 => by norm_num
  | m + 1 => by have := hlt' m; ring_nf at *; linarith [pow_pos (by norm_num : (0 : ℤ) < 3) m]

theorem OMA.solution : type_of% @OMA.S_oeis_a226677.main := by
  intro n hn
  rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | hn2
  · refine ⟨1, by norm_num, odd_one, 1, by norm_num, 1, by norm_num, ?_, ?_, ?_, ?_⟩
    · simp [T]
    · intro q hq hq'; omega
    · simp
    · decide
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hk : Odd ((3 : ℤ) ^ (m + 2) - 2 ^ (m + 2 + 1)) :=
    (Odd.pow (by decide)).sub_even ⟨2 ^ (m + 2), by ring⟩
  have hlt := hlt' m
  set k : ℤ := 3 ^ (m + 2) - 2 ^ (m + 2 + 1) with hkdef
  have hx := iter (m + 2) k hk
  refine ⟨k, by omega, hk, k + 2 ^ (m + 2), by positivity, m + 2 + 1, by omega, ?_, ?_, ?_, ?_⟩
  · rw [Function.iterate_succ_apply', hx _ 0 rfl, T,
      if_pos ⟨3 ^ (m + 2) - 2 ^ (m + 2), by rw [hkdef]; ring⟩,
      show k + 3 ^ (m + 2) * 2 ^ 0 = 2 * (k + 2 ^ (m + 2)) by rw [hkdef]; ring,
      Int.mul_ediv_cancel_left _ two_ne_zero]
  · intro q hq hqp h
    rw [hx q (m + 2 - q) (by omega)] at h
    have h2 : (2 : ℤ) ^ q < 3 ^ q := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    have h3 : (2 : ℤ) ^ (m + 2) = 2 ^ q * 2 ^ (m + 2 - q) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    nlinarith [pow_pos (by norm_num : (0 : ℤ) < 2) (m + 2 - q)]
  · have h0 := Finset.gcd_dvd (f := fun i => (T k)^[i] (k + 2 ^ (m + 2)))
      (Finset.mem_range.2 (by omega : 0 < m + 2 + 1))
    have h1 := Finset.gcd_dvd (f := fun i => (T k)^[i] (k + 2 ^ (m + 2)))
      (Finset.mem_range.2 (by omega : 1 < m + 2 + 1))
    rw [hx 1 (m + 1) (by omega)] at h1
    simp only [Function.iterate_zero_apply] at h0
    obtain ⟨t, ht⟩ : Odd (k + 2 ^ (m + 2)) := hk.add_even ⟨2 ^ (m + 1), by ring⟩
    rw [← Finset.normalize_gcd, normalize_eq_one]
    exact (IsCoprime.pow_left (m := m + 1) (show IsCoprime (2 : ℤ) (k + 2 ^ (m + 2)) from
      ⟨-t, 1, by rw [ht]; ring⟩)).isUnit_of_dvd'
      (by convert dvd_sub h1 h0 using 1; ring) h0
  · rw [Finset.range_add_one, Finset.filter_insert, if_neg, Finset.filter_true_of_mem,
      Finset.card_range]
    · intro i hi
      obtain ⟨j, hj⟩ : ∃ j, m + 2 - i = j + 1 := ⟨m + 1 - i, by simp at hi; omega⟩
      rw [hx i (j + 1) (by simp at hi; omega)]
      exact hk.add_even ⟨3 ^ i * 2 ^ j, by ring⟩
    · rw [hx _ 0 rfl, Int.not_odd_iff_even]
      exact ⟨3 ^ (m + 2) - 2 ^ (m + 2), by rw [hkdef]; ring⟩
