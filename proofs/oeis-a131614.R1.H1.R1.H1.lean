import OMAReductions.R_oeis_a131614_R1_H1_R1
import Mathlib
/-! `3^100 ≡ 1 (mod 10^3)` and `3^500 ≡ 1 (mod 10^4)`; an `8` in the explicit tail is a digit of `3^k`. -/
lemma OMA.A131614.digit (i : ℕ) : ∀ x : ℕ, 0 < x / 10 ^ i → x / 10 ^ i % 10 ∈ Nat.digits 10 x := by
  induction i with
  | zero =>
    intro x hx
    simp only [pow_zero, Nat.div_one] at hx ⊢
    rw [Nat.digits_def' (by norm_num) hx]
    exact List.mem_cons_self ..
  | succ i ih =>
    intro x hx
    have e : x / 10 ^ (i + 1) = x / 10 / 10 ^ i := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    rw [e] at hx ⊢
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with h | h
      · subst h; simp at hx
      · exact h
    rw [Nat.digits_def' (by norm_num) hx0]
    exact List.mem_cons_of_mem _ (ih (x / 10) hx)

lemma OMA.A131614.period (P M q r : ℕ) (h : 3 ^ P % M = 1) : 3 ^ (P * q + r) % M = 3 ^ r % M := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show P * (q + 1) + r = (P * q + r) + P by ring, pow_add, Nat.mul_mod, h, mul_one, Nat.mod_mod, ih]

lemma OMA.A131614.c100_4 (k : ℕ) (h : k % 100 = 4) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 81 := by
    rw [show k = 100 * (k / 100) + 4 by omega, OMA.A131614.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 10 % 10 = 8 := by omega
  have := OMA.A131614.digit 1 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.A131614.c100_7 (k : ℕ) (h : k % 100 = 7) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 187 := by
    rw [show k = 100 * (k / 100) + 7 by omega, OMA.A131614.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 10 % 10 = 8 := by omega
  have := OMA.A131614.digit 1 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.A131614.c100_9 (k : ℕ) (h : k % 100 = 9) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 683 := by
    rw [show k = 100 * (k / 100) + 9 by omega, OMA.A131614.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 10 % 10 = 8 := by omega
  have := OMA.A131614.digit 1 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.A131614.c100_18 (k : ℕ) (h : k % 100 = 18) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 489 := by
    rw [show k = 100 * (k / 100) + 18 by omega, OMA.A131614.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 10 % 10 = 8 := by omega
  have := OMA.A131614.digit 1 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.A131614.c100_23 (k : ℕ) (h : k % 100 = 23) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 827 := by
    rw [show k = 100 * (k / 100) + 23 by omega, OMA.A131614.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 100 % 10 = 8 := by omega
  have := OMA.A131614.digit 2 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, hd] at this

lemma OMA.A131614.c100_24 (k : ℕ) (h : k % 100 = 24) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 481 := by
    rw [show k = 100 * (k / 100) + 24 by omega, OMA.A131614.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 10 % 10 = 8 := by omega
  have := OMA.A131614.digit 1 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.A131614.c100_27 (k : ℕ) (h : k % 100 = 27) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 987 := by
    rw [show k = 100 * (k / 100) + 27 by omega, OMA.A131614.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 10 % 10 = 8 := by omega
  have := OMA.A131614.digit 1 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.A131614.c100_29 (k : ℕ) (h : k % 100 = 29) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 883 := by
    rw [show k = 100 * (k / 100) + 29 by omega, OMA.A131614.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 10 % 10 = 8 := by omega
  have := OMA.A131614.digit 1 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.A131614.c100_32 (k : ℕ) (h : k % 100 = 32) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 841 := by
    rw [show k = 100 * (k / 100) + 32 by omega, OMA.A131614.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 100 % 10 = 8 := by omega
  have := OMA.A131614.digit 2 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, hd] at this

lemma OMA.A131614.c100_38 (k : ℕ) (h : k % 100 = 38) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 89 := by
    rw [show k = 100 * (k / 100) + 38 by omega, OMA.A131614.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 10 % 10 = 8 := by omega
  have := OMA.A131614.digit 1 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.A131614.c100_40 (k : ℕ) (h : k % 100 = 40) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 801 := by
    rw [show k = 100 * (k / 100) + 40 by omega, OMA.A131614.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 100 % 10 = 8 := by omega
  have := OMA.A131614.digit 2 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, hd] at this

lemma OMA.A131614.c100_44 (k : ℕ) (h : k % 100 = 44) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 881 := by
    rw [show k = 100 * (k / 100) + 44 by omega, OMA.A131614.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 10 % 10 = 8 := by omega
  have := OMA.A131614.digit 1 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.A131614.c100_47 (k : ℕ) (h : k % 100 = 47) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 787 := by
    rw [show k = 100 * (k / 100) + 47 by omega, OMA.A131614.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 10 % 10 = 8 := by omega
  have := OMA.A131614.digit 1 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.A131614.c100_49 (k : ℕ) (h : k % 100 = 49) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 83 := by
    rw [show k = 100 * (k / 100) + 49 by omega, OMA.A131614.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 10 % 10 = 8 := by omega
  have := OMA.A131614.digit 1 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.A131614.c100_58 (k : ℕ) (h : k % 100 = 58) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 689 := by
    rw [show k = 100 * (k / 100) + 58 by omega, OMA.A131614.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 10 % 10 = 8 := by omega
  have := OMA.A131614.digit 1 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.A131614.c100_62 (k : ℕ) (h : k % 100 = 62) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 809 := by
    rw [show k = 100 * (k / 100) + 62 by omega, OMA.A131614.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 100 % 10 = 8 := by omega
  have := OMA.A131614.digit 2 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, hd] at this

lemma OMA.A131614.c100_64 (k : ℕ) (h : k % 100 = 64) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 281 := by
    rw [show k = 100 * (k / 100) + 64 by omega, OMA.A131614.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 10 % 10 = 8 := by omega
  have := OMA.A131614.digit 1 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.A131614.c100_65 (k : ℕ) (h : k % 100 = 65) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 843 := by
    rw [show k = 100 * (k / 100) + 65 by omega, OMA.A131614.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 100 % 10 = 8 := by omega
  have := OMA.A131614.digit 2 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, hd] at this

lemma OMA.A131614.c100_67 (k : ℕ) (h : k % 100 = 67) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 587 := by
    rw [show k = 100 * (k / 100) + 67 by omega, OMA.A131614.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 10 % 10 = 8 := by omega
  have := OMA.A131614.digit 1 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.A131614.c100_69 (k : ℕ) (h : k % 100 = 69) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 283 := by
    rw [show k = 100 * (k / 100) + 69 by omega, OMA.A131614.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 10 % 10 = 8 := by omega
  have := OMA.A131614.digit 1 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.A131614.c100_70 (k : ℕ) (h : k % 100 = 70) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 849 := by
    rw [show k = 100 * (k / 100) + 70 by omega, OMA.A131614.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 100 % 10 = 8 := by omega
  have := OMA.A131614.digit 2 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, hd] at this

lemma OMA.A131614.c100_78 (k : ℕ) (h : k % 100 = 78) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 289 := by
    rw [show k = 100 * (k / 100) + 78 by omega, OMA.A131614.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 10 % 10 = 8 := by omega
  have := OMA.A131614.digit 1 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.A131614.c100_79 (k : ℕ) (h : k % 100 = 79) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 867 := by
    rw [show k = 100 * (k / 100) + 79 by omega, OMA.A131614.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 100 % 10 = 8 := by omega
  have := OMA.A131614.digit 2 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, hd] at this

lemma OMA.A131614.c100_81 (k : ℕ) (h : k % 100 = 81) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 803 := by
    rw [show k = 100 * (k / 100) + 81 by omega, OMA.A131614.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 100 % 10 = 8 := by omega
  have := OMA.A131614.digit 2 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, hd] at this

lemma OMA.A131614.c100_84 (k : ℕ) (h : k % 100 = 84) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 681 := by
    rw [show k = 100 * (k / 100) + 84 by omega, OMA.A131614.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 10 % 10 = 8 := by omega
  have := OMA.A131614.digit 1 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.A131614.c100_87 (k : ℕ) (h : k % 100 = 87) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 387 := by
    rw [show k = 100 * (k / 100) + 87 by omega, OMA.A131614.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 10 % 10 = 8 := by omega
  have := OMA.A131614.digit 1 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.A131614.c100_89 (k : ℕ) (h : k % 100 = 89) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 483 := by
    rw [show k = 100 * (k / 100) + 89 by omega, OMA.A131614.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 10 % 10 = 8 := by omega
  have := OMA.A131614.digit 1 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.A131614.c100_98 (k : ℕ) (h : k % 100 = 98) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 1000 = 889 := by
    rw [show k = 100 * (k / 100) + 98 by omega, OMA.A131614.period 100 1000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 10 % 10 = 8 := by omega
  have := OMA.A131614.digit 1 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a131614_R1_H1_R1.H1 := by
  intro k _ _ hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact OMA.A131614.c100_4 k h
  · exact OMA.A131614.c100_7 k h
  · exact OMA.A131614.c100_9 k h
  · exact OMA.A131614.c100_18 k h
  · exact OMA.A131614.c100_23 k h
  · exact OMA.A131614.c100_24 k h
  · exact OMA.A131614.c100_27 k h
  · exact OMA.A131614.c100_29 k h
  · exact OMA.A131614.c100_32 k h
  · exact OMA.A131614.c100_38 k h
  · exact OMA.A131614.c100_40 k h
  · exact OMA.A131614.c100_44 k h
  · exact OMA.A131614.c100_47 k h
  · exact OMA.A131614.c100_49 k h
  · exact OMA.A131614.c100_58 k h
  · exact OMA.A131614.c100_62 k h
  · exact OMA.A131614.c100_64 k h
  · exact OMA.A131614.c100_65 k h
  · exact OMA.A131614.c100_67 k h
  · exact OMA.A131614.c100_69 k h
  · exact OMA.A131614.c100_70 k h
  · exact OMA.A131614.c100_78 k h
  · exact OMA.A131614.c100_79 k h
  · exact OMA.A131614.c100_81 k h
  · exact OMA.A131614.c100_84 k h
  · exact OMA.A131614.c100_87 k h
  · exact OMA.A131614.c100_89 k h
  · exact OMA.A131614.c100_98 k h
