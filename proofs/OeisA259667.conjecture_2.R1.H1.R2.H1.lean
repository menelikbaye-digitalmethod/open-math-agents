import OMAReductions.R_OeisA259667_conjecture_2_R1_H1_R2
import Mathlib
/-! `4^81 ≡ 1 (mod 3^5)`, `4^243 ≡ 1 (mod 3^6)`; a `2` in the explicit tail is a ternary digit. -/
lemma OMA.P89A259667.digit (i : ℕ) : ∀ x : ℕ, 0 < x / 3 ^ i → x / 3 ^ i % 3 ∈ Nat.digits 3 x := by
  induction i with
  | zero =>
    intro x hx
    simp only [pow_zero, Nat.div_one] at hx ⊢
    rw [Nat.digits_def' (by norm_num) hx]
    exact List.mem_cons_self ..
  | succ i ih =>
    intro x hx
    have e : x / 3 ^ (i + 1) = x / 3 / 3 ^ i := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    rw [e] at hx ⊢
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with h | h
      · subst h; simp at hx
      · exact h
    rw [Nat.digits_def' (by norm_num) hx0]
    exact List.mem_cons_of_mem _ (ih (x / 3) hx)

lemma OMA.P89A259667.period (P M q r : ℕ) (h : 4 ^ P % M = 1) : 4 ^ (P * q + r) % M = 4 ^ r % M := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show P * (q + 1) + r = (P * q + r) + P by ring, pow_add, Nat.mul_mod, h, mul_one, Nat.mod_mod, ih]


lemma OMA.P89A259667.c81_2 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 2) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 16 := by
    rw [show j = 81 * (j / 81) + 2 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 3 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 1 x hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A259667.c81_3 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 3) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 64 := by
    rw [show j = 81 * (j / 81) + 3 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 27 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 3 := by
    rw [show (3 : ℕ) ^ 3 = 27 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 3 x hpos
  rwa [show (3 : ℕ) ^ 3 = 27 by norm_num, hd] at this

lemma OMA.P89A259667.c81_5 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 5) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 52 := by
    rw [show j = 81 * (j / 81) + 5 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 3 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 1 x hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A259667.c81_6 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 6) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 208 := by
    rw [show j = 81 * (j / 81) + 6 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 9 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 2 := by
    rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 2 x hpos
  rwa [show (3 : ℕ) ^ 2 = 9 by norm_num, hd] at this

lemma OMA.P89A259667.c81_7 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 7) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 103 := by
    rw [show j = 81 * (j / 81) + 7 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 9 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 2 := by
    rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 2 x hpos
  rwa [show (3 : ℕ) ^ 2 = 9 by norm_num, hd] at this

lemma OMA.P89A259667.c81_8 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 8) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 169 := by
    rw [show j = 81 * (j / 81) + 8 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 3 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 1 x hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A259667.c81_9 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 9) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 190 := by
    rw [show j = 81 * (j / 81) + 9 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 81 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 4 := by
    rw [show (3 : ℕ) ^ 4 = 81 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 4 x hpos
  rwa [show (3 : ℕ) ^ 4 = 81 by norm_num, hd] at this

lemma OMA.P89A259667.c81_11 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 11) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 124 := by
    rw [show j = 81 * (j / 81) + 11 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 3 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 1 x hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A259667.c81_14 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 14) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 160 := by
    rw [show j = 81 * (j / 81) + 14 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 3 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 1 x hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A259667.c81_15 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 15) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 154 := by
    rw [show j = 81 * (j / 81) + 15 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 9 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 2 := by
    rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 2 x hpos
  rwa [show (3 : ℕ) ^ 2 = 9 by norm_num, hd] at this

lemma OMA.P89A259667.c81_16 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 16) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 130 := by
    rw [show j = 81 * (j / 81) + 16 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 9 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 2 := by
    rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 2 x hpos
  rwa [show (3 : ℕ) ^ 2 = 9 by norm_num, hd] at this

lemma OMA.P89A259667.c81_17 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 17) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 34 := by
    rw [show j = 81 * (j / 81) + 17 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 3 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 1 x hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A259667.c81_18 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 18) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 136 := by
    rw [show j = 81 * (j / 81) + 18 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 27 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 3 := by
    rw [show (3 : ℕ) ^ 3 = 27 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 3 x hpos
  rwa [show (3 : ℕ) ^ 3 = 27 by norm_num, hd] at this

lemma OMA.P89A259667.c81_19 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 19) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 58 := by
    rw [show j = 81 * (j / 81) + 19 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 27 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 3 := by
    rw [show (3 : ℕ) ^ 3 = 27 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 3 x hpos
  rwa [show (3 : ℕ) ^ 3 = 27 by norm_num, hd] at this

lemma OMA.P89A259667.c81_20 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 20) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 232 := by
    rw [show j = 81 * (j / 81) + 20 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 3 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 1 x hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A259667.c81_21 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 21) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 199 := by
    rw [show j = 81 * (j / 81) + 21 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 81 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 4 := by
    rw [show (3 : ℕ) ^ 4 = 81 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 4 x hpos
  rwa [show (3 : ℕ) ^ 4 = 81 by norm_num, hd] at this

lemma OMA.P89A259667.c81_22 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 22) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 67 := by
    rw [show j = 81 * (j / 81) + 22 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 27 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 3 := by
    rw [show (3 : ℕ) ^ 3 = 27 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 3 x hpos
  rwa [show (3 : ℕ) ^ 3 = 27 by norm_num, hd] at this

lemma OMA.P89A259667.c81_23 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 23) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 25 := by
    rw [show j = 81 * (j / 81) + 23 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 3 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 1 x hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A259667.c81_24 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 24) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 100 := by
    rw [show j = 81 * (j / 81) + 24 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 9 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 2 := by
    rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 2 x hpos
  rwa [show (3 : ℕ) ^ 2 = 9 by norm_num, hd] at this

lemma OMA.P89A259667.c81_25 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 25) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 157 := by
    rw [show j = 81 * (j / 81) + 25 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 9 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 2 := by
    rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 2 x hpos
  rwa [show (3 : ℕ) ^ 2 = 9 by norm_num, hd] at this

lemma OMA.P89A259667.c81_26 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 26) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 142 := by
    rw [show j = 81 * (j / 81) + 26 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 3 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 1 x hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A259667.c81_29 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 29) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 97 := by
    rw [show j = 81 * (j / 81) + 29 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 3 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 1 x hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A259667.c81_30 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 30) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 145 := by
    rw [show j = 81 * (j / 81) + 30 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 27 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 3 := by
    rw [show (3 : ℕ) ^ 3 = 27 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 3 x hpos
  rwa [show (3 : ℕ) ^ 3 = 27 by norm_num, hd] at this

lemma OMA.P89A259667.c81_32 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 32) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 133 := by
    rw [show j = 81 * (j / 81) + 32 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 3 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 1 x hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A259667.c81_33 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 33) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 46 := by
    rw [show j = 81 * (j / 81) + 33 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 9 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 2 := by
    rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 2 x hpos
  rwa [show (3 : ℕ) ^ 2 = 9 by norm_num, hd] at this

lemma OMA.P89A259667.c81_34 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 34) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 184 := by
    rw [show j = 81 * (j / 81) + 34 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 9 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 2 := by
    rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 2 x hpos
  rwa [show (3 : ℕ) ^ 2 = 9 by norm_num, hd] at this

lemma OMA.P89A259667.c81_35 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 35) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 7 := by
    rw [show j = 81 * (j / 81) + 35 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 3 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 1 x hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A259667.c81_38 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 38) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 205 := by
    rw [show j = 81 * (j / 81) + 38 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 3 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 1 x hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A259667.c81_41 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 41) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 241 := by
    rw [show j = 81 * (j / 81) + 41 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 3 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 1 x hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A259667.c81_42 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 42) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 235 := by
    rw [show j = 81 * (j / 81) + 42 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 9 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 2 := by
    rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 2 x hpos
  rwa [show (3 : ℕ) ^ 2 = 9 by norm_num, hd] at this

lemma OMA.P89A259667.c81_43 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 43) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 211 := by
    rw [show j = 81 * (j / 81) + 43 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 9 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 2 := by
    rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 2 x hpos
  rwa [show (3 : ℕ) ^ 2 = 9 by norm_num, hd] at this

lemma OMA.P89A259667.c81_44 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 44) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 115 := by
    rw [show j = 81 * (j / 81) + 44 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 3 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 1 x hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A259667.c81_45 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 45) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 217 := by
    rw [show j = 81 * (j / 81) + 45 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 27 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 3 := by
    rw [show (3 : ℕ) ^ 3 = 27 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 3 x hpos
  rwa [show (3 : ℕ) ^ 3 = 27 by norm_num, hd] at this

lemma OMA.P89A259667.c81_46 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 46) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 139 := by
    rw [show j = 81 * (j / 81) + 46 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 27 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 3 := by
    rw [show (3 : ℕ) ^ 3 = 27 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 3 x hpos
  rwa [show (3 : ℕ) ^ 3 = 27 by norm_num, hd] at this

lemma OMA.P89A259667.c81_47 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 47) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 70 := by
    rw [show j = 81 * (j / 81) + 47 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 3 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 1 x hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A259667.c81_49 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 49) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 148 := by
    rw [show j = 81 * (j / 81) + 49 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 27 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 3 := by
    rw [show (3 : ℕ) ^ 3 = 27 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 3 x hpos
  rwa [show (3 : ℕ) ^ 3 = 27 by norm_num, hd] at this

lemma OMA.P89A259667.c81_50 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 50) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 106 := by
    rw [show j = 81 * (j / 81) + 50 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 3 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 1 x hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A259667.c81_51 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 51) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 181 := by
    rw [show j = 81 * (j / 81) + 51 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 9 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 2 := by
    rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 2 x hpos
  rwa [show (3 : ℕ) ^ 2 = 9 by norm_num, hd] at this

lemma OMA.P89A259667.c81_52 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 52) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 238 := by
    rw [show j = 81 * (j / 81) + 52 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 9 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 2 := by
    rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 2 x hpos
  rwa [show (3 : ℕ) ^ 2 = 9 by norm_num, hd] at this

lemma OMA.P89A259667.c81_53 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 53) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 223 := by
    rw [show j = 81 * (j / 81) + 53 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 3 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 1 x hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A259667.c81_54 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 54) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 163 := by
    rw [show j = 81 * (j / 81) + 54 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 81 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 4 := by
    rw [show (3 : ℕ) ^ 4 = 81 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 4 x hpos
  rwa [show (3 : ℕ) ^ 4 = 81 by norm_num, hd] at this

lemma OMA.P89A259667.c81_55 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 55) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 166 := by
    rw [show j = 81 * (j / 81) + 55 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 81 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 4 := by
    rw [show (3 : ℕ) ^ 4 = 81 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 4 x hpos
  rwa [show (3 : ℕ) ^ 4 = 81 by norm_num, hd] at this

lemma OMA.P89A259667.c81_56 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 56) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 178 := by
    rw [show j = 81 * (j / 81) + 56 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 3 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 1 x hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A259667.c81_57 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 57) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 226 := by
    rw [show j = 81 * (j / 81) + 57 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 27 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 3 := by
    rw [show (3 : ℕ) ^ 3 = 27 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 3 x hpos
  rwa [show (3 : ℕ) ^ 3 = 27 by norm_num, hd] at this

lemma OMA.P89A259667.c81_58 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 58) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 175 := by
    rw [show j = 81 * (j / 81) + 58 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 81 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 4 := by
    rw [show (3 : ℕ) ^ 4 = 81 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 4 x hpos
  rwa [show (3 : ℕ) ^ 4 = 81 by norm_num, hd] at this

lemma OMA.P89A259667.c81_59 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 59) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 214 := by
    rw [show j = 81 * (j / 81) + 59 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 3 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 1 x hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A259667.c81_60 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 60) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 127 := by
    rw [show j = 81 * (j / 81) + 60 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 9 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 2 := by
    rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 2 x hpos
  rwa [show (3 : ℕ) ^ 2 = 9 by norm_num, hd] at this

lemma OMA.P89A259667.c81_61 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 61) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 22 := by
    rw [show j = 81 * (j / 81) + 61 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 9 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 2 := by
    rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 2 x hpos
  rwa [show (3 : ℕ) ^ 2 = 9 by norm_num, hd] at this

lemma OMA.P89A259667.c81_62 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 62) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 88 := by
    rw [show j = 81 * (j / 81) + 62 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 3 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 1 x hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A259667.c81_64 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 64) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 193 := by
    rw [show j = 81 * (j / 81) + 64 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 81 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 4 := by
    rw [show (3 : ℕ) ^ 4 = 81 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 4 x hpos
  rwa [show (3 : ℕ) ^ 4 = 81 by norm_num, hd] at this

lemma OMA.P89A259667.c81_65 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 65) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 43 := by
    rw [show j = 81 * (j / 81) + 65 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 3 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 1 x hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A259667.c81_66 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 66) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 172 := by
    rw [show j = 81 * (j / 81) + 66 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 81 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 4 := by
    rw [show (3 : ℕ) ^ 4 = 81 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 4 x hpos
  rwa [show (3 : ℕ) ^ 4 = 81 by norm_num, hd] at this

lemma OMA.P89A259667.c81_67 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 67) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 202 := by
    rw [show j = 81 * (j / 81) + 67 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 81 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 4 := by
    rw [show (3 : ℕ) ^ 4 = 81 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 4 x hpos
  rwa [show (3 : ℕ) ^ 4 = 81 by norm_num, hd] at this

lemma OMA.P89A259667.c81_68 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 68) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 79 := by
    rw [show j = 81 * (j / 81) + 68 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 3 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 1 x hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A259667.c81_69 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 69) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 73 := by
    rw [show j = 81 * (j / 81) + 69 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 9 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 2 := by
    rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 2 x hpos
  rwa [show (3 : ℕ) ^ 2 = 9 by norm_num, hd] at this

lemma OMA.P89A259667.c81_70 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 70) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 49 := by
    rw [show j = 81 * (j / 81) + 70 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 9 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 2 := by
    rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 2 x hpos
  rwa [show (3 : ℕ) ^ 2 = 9 by norm_num, hd] at this

lemma OMA.P89A259667.c81_71 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 71) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 196 := by
    rw [show j = 81 * (j / 81) + 71 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 3 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 1 x hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A259667.c81_72 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 72) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 55 := by
    rw [show j = 81 * (j / 81) + 72 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 27 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 3 := by
    rw [show (3 : ℕ) ^ 3 = 27 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 3 x hpos
  rwa [show (3 : ℕ) ^ 3 = 27 by norm_num, hd] at this

lemma OMA.P89A259667.c81_73 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 73) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 220 := by
    rw [show j = 81 * (j / 81) + 73 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 27 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 3 := by
    rw [show (3 : ℕ) ^ 3 = 27 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 3 x hpos
  rwa [show (3 : ℕ) ^ 3 = 27 by norm_num, hd] at this

lemma OMA.P89A259667.c81_74 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 74) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 151 := by
    rw [show j = 81 * (j / 81) + 74 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 3 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 1 x hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A259667.c81_76 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 76) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 229 := by
    rw [show j = 81 * (j / 81) + 76 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 27 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 3 := by
    rw [show (3 : ℕ) ^ 3 = 27 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 3 x hpos
  rwa [show (3 : ℕ) ^ 3 = 27 by norm_num, hd] at this

lemma OMA.P89A259667.c81_77 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 77) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 187 := by
    rw [show j = 81 * (j / 81) + 77 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 3 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 1 x hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A259667.c81_78 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 78) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 19 := by
    rw [show j = 81 * (j / 81) + 78 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 9 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 2 := by
    rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 2 x hpos
  rwa [show (3 : ℕ) ^ 2 = 9 by norm_num, hd] at this

lemma OMA.P89A259667.c81_79 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 79) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 76 := by
    rw [show j = 81 * (j / 81) + 79 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 9 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 2 := by
    rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 2 x hpos
  rwa [show (3 : ℕ) ^ 2 = 9 by norm_num, hd] at this

lemma OMA.P89A259667.c81_80 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 81 = 80) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 243 ≤ 4 ^ j := le_trans (by norm_num : 243 ≤ 4 ^ 5) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 243 = 61 := by
    rw [show j = 81 * (j / 81) + 80 by omega, OMA.P89A259667.period 81 243 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 3 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 1 := by
    rw [show (3 : ℕ) ^ 1 = 3 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 1 x hpos
  rwa [show (3 : ℕ) ^ 1 = 3 by norm_num, hd] at this

lemma OMA.P89A259667.c243_27 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 243 = 27) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 729 ≤ 4 ^ j := le_trans (by norm_num : 729 ≤ 4 ^ 6) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 729 = 568 := by
    rw [show j = 243 * (j / 243) + 27 by omega, OMA.P89A259667.period 243 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 243 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 5 x hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A259667.c243_39 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 243 = 39) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 729 ≤ 4 ^ j := le_trans (by norm_num : 729 ≤ 4 ^ 6) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 729 = 577 := by
    rw [show j = 243 * (j / 243) + 39 by omega, OMA.P89A259667.period 243 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 243 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 5 x hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A259667.c243_48 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 243 = 48) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 729 ≤ 4 ^ j := le_trans (by norm_num : 729 ≤ 4 ^ 6) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 729 = 523 := by
    rw [show j = 243 * (j / 243) + 48 by omega, OMA.P89A259667.period 243 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 243 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 5 x hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A259667.c243_85 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 243 = 85) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 729 ≤ 4 ^ j := le_trans (by norm_num : 729 ≤ 4 ^ 6) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 729 = 499 := by
    rw [show j = 243 * (j / 243) + 85 by omega, OMA.P89A259667.period 243 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 243 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 5 x hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A259667.c243_91 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 243 = 91) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 729 ≤ 4 ^ j := le_trans (by norm_num : 729 ≤ 4 ^ 6) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 729 = 517 := by
    rw [show j = 243 * (j / 243) + 91 by omega, OMA.P89A259667.period 243 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 243 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 5 x hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A259667.c243_112 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 243 = 112) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 729 ≤ 4 ^ j := le_trans (by norm_num : 729 ≤ 4 ^ 6) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 729 = 580 := by
    rw [show j = 243 * (j / 243) + 112 by omega, OMA.P89A259667.period 243 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 243 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 5 x hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A259667.c243_117 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 243 = 117) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 729 ≤ 4 ^ j := le_trans (by norm_num : 729 ≤ 4 ^ 6) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 729 = 514 := by
    rw [show j = 243 * (j / 243) + 117 by omega, OMA.P89A259667.period 243 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 243 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 5 x hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A259667.c243_118 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 243 = 118) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 729 ≤ 4 ^ j := le_trans (by norm_num : 729 ≤ 4 ^ 6) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 729 = 598 := by
    rw [show j = 243 * (j / 243) + 118 by omega, OMA.P89A259667.period 243 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 243 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 5 x hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A259667.c243_156 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 243 = 156) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 729 ≤ 4 ^ j := le_trans (by norm_num : 729 ≤ 4 ^ 6) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 729 = 604 := by
    rw [show j = 243 * (j / 243) + 156 by omega, OMA.P89A259667.period 243 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 243 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 5 x hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A259667.c243_162 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 243 = 162) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 729 ≤ 4 ^ j := le_trans (by norm_num : 729 ≤ 4 ^ 6) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 729 = 487 := by
    rw [show j = 243 * (j / 243) + 162 by omega, OMA.P89A259667.period 243 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 243 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 5 x hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A259667.c243_163 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 243 = 163) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 729 ≤ 4 ^ j := le_trans (by norm_num : 729 ≤ 4 ^ 6) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 729 = 490 := by
    rw [show j = 243 * (j / 243) + 163 by omega, OMA.P89A259667.period 243 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 243 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 5 x hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A259667.c243_174 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 243 = 174) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 729 ≤ 4 ^ j := le_trans (by norm_num : 729 ≤ 4 ^ 6) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 729 = 496 := by
    rw [show j = 243 * (j / 243) + 174 by omega, OMA.P89A259667.period 243 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 243 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 5 x hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A259667.c243_175 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 243 = 175) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 729 ≤ 4 ^ j := le_trans (by norm_num : 729 ≤ 4 ^ 6) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 729 = 526 := by
    rw [show j = 243 * (j / 243) + 175 by omega, OMA.P89A259667.period 243 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 243 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 5 x hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A259667.c243_190 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 243 = 190) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 729 ≤ 4 ^ j := le_trans (by norm_num : 729 ≤ 4 ^ 6) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 729 = 571 := by
    rw [show j = 243 * (j / 243) + 190 by omega, OMA.P89A259667.period 243 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 243 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 5 x hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A259667.c243_202 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 243 = 202) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 729 ≤ 4 ^ j := le_trans (by norm_num : 729 ≤ 4 ^ 6) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 729 = 607 := by
    rw [show j = 243 * (j / 243) + 202 by omega, OMA.P89A259667.period 243 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 243 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 5 x hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

lemma OMA.P89A259667.c243_225 (j : ℕ) (hj : 3^15 ≤ j) (h : j % 243 = 225) : 2 ∈ Nat.digits 3 (4^j) := by
  have hbig : 729 ≤ 4 ^ j := le_trans (by norm_num : 729 ≤ 4 ^ 6) (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hj))
  have ht : 4 ^ j % 729 = 595 := by
    rw [show j = 243 * (j / 243) + 225 by omega, OMA.P89A259667.period 243 729 _ _ (by decide +kernel)]
    decide +kernel
  generalize 4 ^ j = x at ht hbig
  have hd : x / 243 % 3 = 2 := by omega
  have hpos : 0 < x / 3 ^ 5 := by
    rw [show (3 : ℕ) ^ 5 = 243 by norm_num]; exact Nat.div_pos (by omega) (by norm_num)
  have := OMA.P89A259667.digit 5 x hpos
  rwa [show (3 : ℕ) ^ 5 = 243 by norm_num, hd] at this

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_OeisA259667_conjecture_2_R1_H1_R2.H1 := by
  intro j hj _ hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact OMA.P89A259667.c81_2 j hj h
  · exact OMA.P89A259667.c81_3 j hj h
  · exact OMA.P89A259667.c81_5 j hj h
  · exact OMA.P89A259667.c81_6 j hj h
  · exact OMA.P89A259667.c81_7 j hj h
  · exact OMA.P89A259667.c81_8 j hj h
  · exact OMA.P89A259667.c81_9 j hj h
  · exact OMA.P89A259667.c81_11 j hj h
  · exact OMA.P89A259667.c81_14 j hj h
  · exact OMA.P89A259667.c81_15 j hj h
  · exact OMA.P89A259667.c81_16 j hj h
  · exact OMA.P89A259667.c81_17 j hj h
  · exact OMA.P89A259667.c81_18 j hj h
  · exact OMA.P89A259667.c81_19 j hj h
  · exact OMA.P89A259667.c81_20 j hj h
  · exact OMA.P89A259667.c81_21 j hj h
  · exact OMA.P89A259667.c81_22 j hj h
  · exact OMA.P89A259667.c81_23 j hj h
  · exact OMA.P89A259667.c81_24 j hj h
  · exact OMA.P89A259667.c81_25 j hj h
  · exact OMA.P89A259667.c81_26 j hj h
  · exact OMA.P89A259667.c81_29 j hj h
  · exact OMA.P89A259667.c81_30 j hj h
  · exact OMA.P89A259667.c81_32 j hj h
  · exact OMA.P89A259667.c81_33 j hj h
  · exact OMA.P89A259667.c81_34 j hj h
  · exact OMA.P89A259667.c81_35 j hj h
  · exact OMA.P89A259667.c81_38 j hj h
  · exact OMA.P89A259667.c81_41 j hj h
  · exact OMA.P89A259667.c81_42 j hj h
  · exact OMA.P89A259667.c81_43 j hj h
  · exact OMA.P89A259667.c81_44 j hj h
  · exact OMA.P89A259667.c81_45 j hj h
  · exact OMA.P89A259667.c81_46 j hj h
  · exact OMA.P89A259667.c81_47 j hj h
  · exact OMA.P89A259667.c81_49 j hj h
  · exact OMA.P89A259667.c81_50 j hj h
  · exact OMA.P89A259667.c81_51 j hj h
  · exact OMA.P89A259667.c81_52 j hj h
  · exact OMA.P89A259667.c81_53 j hj h
  · exact OMA.P89A259667.c81_54 j hj h
  · exact OMA.P89A259667.c81_55 j hj h
  · exact OMA.P89A259667.c81_56 j hj h
  · exact OMA.P89A259667.c81_57 j hj h
  · exact OMA.P89A259667.c81_58 j hj h
  · exact OMA.P89A259667.c81_59 j hj h
  · exact OMA.P89A259667.c81_60 j hj h
  · exact OMA.P89A259667.c81_61 j hj h
  · exact OMA.P89A259667.c81_62 j hj h
  · exact OMA.P89A259667.c81_64 j hj h
  · exact OMA.P89A259667.c81_65 j hj h
  · exact OMA.P89A259667.c81_66 j hj h
  · exact OMA.P89A259667.c81_67 j hj h
  · exact OMA.P89A259667.c81_68 j hj h
  · exact OMA.P89A259667.c81_69 j hj h
  · exact OMA.P89A259667.c81_70 j hj h
  · exact OMA.P89A259667.c81_71 j hj h
  · exact OMA.P89A259667.c81_72 j hj h
  · exact OMA.P89A259667.c81_73 j hj h
  · exact OMA.P89A259667.c81_74 j hj h
  · exact OMA.P89A259667.c81_76 j hj h
  · exact OMA.P89A259667.c81_77 j hj h
  · exact OMA.P89A259667.c81_78 j hj h
  · exact OMA.P89A259667.c81_79 j hj h
  · exact OMA.P89A259667.c81_80 j hj h
