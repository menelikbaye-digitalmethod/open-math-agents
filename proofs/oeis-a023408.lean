import OMAStatements.S_oeis_a023408

namespace OMA.ComplementaryDigits

open OMA.S_oeis_a023408

/-- Dividing by the common power of two leaves a parity test for the new digit. -/
private lemma divides_iff (k u d : ℕ) :
    2^(k+1) ∣ 2^k * u + d * 10^k ↔ 2 ∣ u + d := by
  have hten : (10 : ℕ)^k = 2^k * 5^k := by rw [← mul_pow]; norm_num
  rw [hten, pow_succ, show 2^k * u + d * (2^k * 5^k) = 2^k * (u + d * 5^k) by ring,
    Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2^k)]
  simp only [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod,
    Nat.odd_iff.mp (show Odd (5^k : ℕ) from (by decide : Odd (5 : ℕ)).pow), mul_one, Nat.mod_mod]

/-- From one digit onward the two suffixes sum to a power of ten. -/
private lemma complementary (k : ℕ) :
    2^(k+1) ∣ x56 (k+1) ∧ x56 (k+1) + x34 (k+1) = 10^(k+1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    generalize k + 1 = t at *
    obtain ⟨⟨u, hu⟩, hs⟩ := ih
    have hten : (10 : ℕ)^t = 2^t * 5^t := by rw [← mul_pow]; norm_num
    have hy : 2^t ∣ x34 t := by
      have h : 2^t ∣ x56 t + x34 t := ⟨5^t, hs.trans hten⟩
      exact (Nat.dvd_add_iff_right ⟨u, hu⟩).mpr h
    obtain ⟨v, hv⟩ := hy
    have huv : u + v = 5^t := by
      apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^t)
      rw [Nat.mul_add, ← hu, ← hv]
      exact hs.trans hten
    have parity := Nat.odd_iff.mp (show Odd (5^t : ℕ) from (by decide : Odd (5 : ℕ)).pow)
    simp only [x56, x34, hu, hv, divides_iff]
    rw [hu, hv] at hs
    rw [pow_succ 10]
    split_ifs <;> simp only [divides_iff] <;> omega

private lemma bounds (k : ℕ) : x56 k < 10^k ∧ x34 k < 10^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [x56, x34, pow_succ 10]
    split_ifs <;> omega

/-- The two new leading digits sum to nine because the shorter suffixes sum to a power of ten. -/
theorem solution (n : ℕ) (hn : 1 < n) : a n + b n = 9 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n-2, by omega⟩
  let t := k + 1
  have h := (complementary t).2
  have prev : x56 t + x34 t = 10^t := (complementary k).2
  have leading (x d : ℕ) (hx : x < 10^t) (hd : d < 10) :
      (x + d * 10^t) / 10^t % 10 = d := by
    rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hx, zero_add, Nat.mod_eq_of_lt hd]
  change (x56 (t+1) / 10^t % 10) + (x34 (t+1) / 10^t % 10) = 9
  clear_value t
  have hpos : 0 < 10^t := by positivity
  simp only [x56, x34, pow_succ 10 t] at h ⊢
  split_ifs at h ⊢ <;> simp [leading, (bounds t).1, (bounds t).2] <;> omega

end OMA.ComplementaryDigits

theorem OMA.solution : type_of% @OMA.S_oeis_a023408.main := OMA.ComplementaryDigits.solution
