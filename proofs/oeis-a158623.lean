import OMAStatements.S_oeis_a158623

open OMA.S_oeis_a158623

lemma F (m : ℕ) (hm : 2 ≤ m) : fraction m = 2 * ((m : ℚ) ^ 2 + m + 1) / (3 * m * (m + 1)) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [fraction]
  | succ k hk ih =>
    rw [fraction, Finset.prod_Icc_succ_top (by omega), ← fraction, ih]
    push_cast
    field_simp
    ring

lemma L (m : ℕ) (hm : 2 ≤ m) : 2 * term m = (if m % 3 = 1 then 1 else 3) * (m * (m + 1)) := by
  obtain ⟨T, hT⟩ := Nat.even_mul_succ_self m
  have D : ∀ A B : ℤ, IsCoprime A B → 0 < B → A * (3 * T) = (2 * T + 1) * B → (term m : ℤ) = B := fun A B hc hB h => by
    rw [term, ← Rat.den_div_eq_of_coprime hB (Int.isCoprime_iff_gcd_eq_one.1 hc), F m hm]
    congr 2
    rw [div_eq_div_iff (by positivity) (by positivity)]
    qify at h hT
    linear_combination -2 * h + (2 * B - 3 * A) * hT
  have e := Nat.mul_mod m (m + 1) 3
  split_ifs with h
  · obtain ⟨j, rfl⟩ : ∃ j, T = 3 * j + 1 := ⟨T / 3, by rw [h] at e; omega⟩
    have := D (2 * j + 1) (3 * j + 1) ⟨3, -2, by ring⟩ (by omega) (by push_cast; ring)
    omega
  · obtain ⟨j, rfl⟩ : ∃ j, T = 3 * j := ⟨T / 3, by rcases (by omega : m % 3 = 0 ∨ m % 3 = 2) with h | h <;> rw [h] at e <;> omega⟩
    have := D (6 * j + 1) (9 * j) ⟨1 - 6 * j, 4 * j, by ring⟩ (by nlinarith) (by push_cast; ring)
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a158623.main := by
  intro n hn
  have := L n hn
  have := L (n + 3) (by omega)
  have := L (n + 6) (by omega)
  have := L (n + 9) (by omega)
  split_ifs at * <;> (try omega) <;> linarith
