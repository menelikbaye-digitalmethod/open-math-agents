import OMAStatements.S_oeis_a173644

open OMA.S_oeis_a173644

-- 7 a(n) = d (2n + d), where d = (5n + 6) % 7 + 1 is the least d >= 1 with 7 | 2n + d.
theorem OMA.solution : type_of% @OMA.S_oeis_a173644.main := by
  have c (n d : ℕ) (hd : d = (5 * n + 6) % 7 + 1) : 7 * a n = d * (2 * n + d) := by
    obtain ⟨q, hq⟩ : 7 ∣ 2 * n + d := by omega
    have E : ∃ m, 0 < m ∧ IsSquare (n ^ 2 + 7 * m) := ⟨2 * n + 7, by omega, ⟨n + 7, by ring⟩⟩
    have h1 : a n ≤ d * q := Nat.find_min' E ⟨Nat.mul_pos (by omega) (by omega), n + d, by nlinarith⟩
    obtain ⟨h0, s, hs⟩ : 0 < a n ∧ IsSquare (n ^ 2 + 7 * a n) := Nat.find_spec E
    have hns : n < s := by nlinarith
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hns.le
    have h7 : 7 * a n = e * (2 * n + e) := by nlinarith
    have : d ≤ e := by
      rcases Nat.prime_seven.dvd_mul.mp ⟨_, h7.symm⟩ with h | h <;> omega
    have := Nat.mul_le_mul this (by omega : 2 * n + d ≤ 2 * n + e)
    rw [hq] at this ⊢
    linarith
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 14 := ⟨n - 14, by omega⟩
  set d := (5 * N + 6) % 7 + 1 with hd
  have := c N d hd
  have := c (N + 7) d (by omega)
  have := c (N + 14) d (by omega)
  simp only [show N + 14 - 7 = N + 7 by omega, Nat.add_sub_cancel]
  linarith
