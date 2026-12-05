import OMAReductions.R_oeis_a007377_R1_H1_R1
import Mathlib
/-! `2^100 ≡ 1 (mod 5^3)`, `2^500 ≡ 1 (mod 5^4)`; for `k ≥ d` the last `d` digits of `2^k` are periodic. -/
lemma OMA.P89A007377.digit (i : ℕ) : ∀ x : ℕ, 0 < x / 10 ^ i → x / 10 ^ i % 10 ∈ Nat.digits 10 x := by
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

lemma OMA.P89A007377.period (d P : ℕ) (hP : 2 ^ P % 5 ^ d = 1) (r : ℕ) (hr : d ≤ r) :
    ∀ q : ℕ, 2 ^ (P * q + r) % 10 ^ d = 2 ^ r % 10 ^ d := by
  have h10 : (10 : ℕ) ^ d = 2 ^ d * 5 ^ d := by rw [← mul_pow]; norm_num
  have key : ∀ B : ℕ, (2 ^ d * (B * 2 ^ P)) % 10 ^ d = (2 ^ d * B) % 10 ^ d := by
    intro B
    rw [h10, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mul_mod, hP, mul_one, Nat.mod_mod]
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ]
    calc 2 ^ (P * q + P + r) % 10 ^ d = (2 ^ d * (2 ^ (P * q + r - d) * 2 ^ P)) % 10 ^ d := by
          rw [← pow_add, ← pow_add]; congr 2; omega
      _ = (2 ^ d * 2 ^ (P * q + r - d)) % 10 ^ d := key _
      _ = 2 ^ (P * q + r) % 10 ^ d := by rw [← pow_add]; congr 2; omega
      _ = 2 ^ r % 10 ^ d := ih


lemma OMA.P89A007377.c100_2 (k : ℕ) (hk : 62588 ≤ k) (h : k % 100 = 2) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 1000 = 504 := by
    rw [show k = 100 * (k / 100 - 1) + 102 by omega]
    rw [show (1000 : ℕ) = 10 ^ 3 by norm_num, OMA.P89A007377.period 3 100 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 3 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 3 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 10 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 1 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.P89A007377.c100_3 (k : ℕ) (hk : 62588 ≤ k) (h : k % 100 = 3) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 1000 = 8 := by
    rw [show k = 100 * (k / 100 - 1) + 103 by omega]
    rw [show (1000 : ℕ) = 10 ^ 3 by norm_num, OMA.P89A007377.period 3 100 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 3 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 3 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 10 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 1 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.P89A007377.c100_4 (k : ℕ) (hk : 62588 ≤ k) (h : k % 100 = 4) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 1000 = 16 := by
    rw [show k = 100 * (k / 100 - 1) + 104 by omega]
    rw [show (1000 : ℕ) = 10 ^ 3 by norm_num, OMA.P89A007377.period 3 100 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 3 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 3 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 100 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 2 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, hd] at this

lemma OMA.P89A007377.c100_5 (k : ℕ) (hk : 62588 ≤ k) (h : k % 100 = 5) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 1000 = 32 := by
    rw [show k = 100 * (k / 100 - 1) + 105 by omega]
    rw [show (1000 : ℕ) = 10 ^ 3 by norm_num, OMA.P89A007377.period 3 100 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 3 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 3 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 100 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 2 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, hd] at this

lemma OMA.P89A007377.c100_6 (k : ℕ) (hk : 62588 ≤ k) (h : k % 100 = 6) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 1000 = 64 := by
    rw [show k = 100 * (k / 100 - 1) + 106 by omega]
    rw [show (1000 : ℕ) = 10 ^ 3 by norm_num, OMA.P89A007377.period 3 100 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 3 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 3 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 100 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 2 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, hd] at this

lemma OMA.P89A007377.c100_10 (k : ℕ) (hk : 62588 ≤ k) (h : k % 100 = 10) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 1000 = 24 := by
    rw [show k = 100 * (k / 100 - 1) + 110 by omega]
    rw [show (1000 : ℕ) = 10 ^ 3 by norm_num, OMA.P89A007377.period 3 100 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 3 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 3 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 100 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 2 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, hd] at this

lemma OMA.P89A007377.c100_11 (k : ℕ) (hk : 62588 ≤ k) (h : k % 100 = 11) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 1000 = 48 := by
    rw [show k = 100 * (k / 100 - 1) + 111 by omega]
    rw [show (1000 : ℕ) = 10 ^ 3 by norm_num, OMA.P89A007377.period 3 100 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 3 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 3 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 100 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 2 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, hd] at this

lemma OMA.P89A007377.c100_12 (k : ℕ) (hk : 62588 ≤ k) (h : k % 100 = 12) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 1000 = 96 := by
    rw [show k = 100 * (k / 100 - 1) + 112 by omega]
    rw [show (1000 : ℕ) = 10 ^ 3 by norm_num, OMA.P89A007377.period 3 100 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 3 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 3 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 100 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 2 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, hd] at this

lemma OMA.P89A007377.c100_17 (k : ℕ) (hk : 62588 ≤ k) (h : k % 100 = 17) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 1000 = 72 := by
    rw [show k = 100 * (k / 100 - 1) + 117 by omega]
    rw [show (1000 : ℕ) = 10 ^ 3 by norm_num, OMA.P89A007377.period 3 100 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 3 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 3 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 100 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 2 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, hd] at this

lemma OMA.P89A007377.c100_22 (k : ℕ) (hk : 62588 ≤ k) (h : k % 100 = 22) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 1000 = 304 := by
    rw [show k = 100 * (k / 100 - 1) + 122 by omega]
    rw [show (1000 : ℕ) = 10 ^ 3 by norm_num, OMA.P89A007377.period 3 100 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 3 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 3 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 10 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 1 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.P89A007377.c100_23 (k : ℕ) (hk : 62588 ≤ k) (h : k % 100 = 23) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 1000 = 608 := by
    rw [show k = 100 * (k / 100 - 1) + 123 by omega]
    rw [show (1000 : ℕ) = 10 ^ 3 by norm_num, OMA.P89A007377.period 3 100 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 3 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 3 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 10 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 1 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.P89A007377.c100_42 (k : ℕ) (hk : 62588 ≤ k) (h : k % 100 = 42) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 1000 = 104 := by
    rw [show k = 100 * (k / 100 - 1) + 142 by omega]
    rw [show (1000 : ℕ) = 10 ^ 3 by norm_num, OMA.P89A007377.period 3 100 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 3 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 3 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 10 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 1 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.P89A007377.c100_43 (k : ℕ) (hk : 62588 ≤ k) (h : k % 100 = 43) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 1000 = 208 := by
    rw [show k = 100 * (k / 100 - 1) + 143 by omega]
    rw [show (1000 : ℕ) = 10 ^ 3 by norm_num, OMA.P89A007377.period 3 100 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 3 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 3 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 10 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 1 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.P89A007377.c100_62 (k : ℕ) (hk : 62588 ≤ k) (h : k % 100 = 62) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 1000 = 904 := by
    rw [show k = 100 * (k / 100 - 1) + 162 by omega]
    rw [show (1000 : ℕ) = 10 ^ 3 by norm_num, OMA.P89A007377.period 3 100 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 3 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 3 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 10 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 1 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.P89A007377.c100_63 (k : ℕ) (hk : 62588 ≤ k) (h : k % 100 = 63) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 1000 = 808 := by
    rw [show k = 100 * (k / 100 - 1) + 163 by omega]
    rw [show (1000 : ℕ) = 10 ^ 3 by norm_num, OMA.P89A007377.period 3 100 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 3 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 3 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 10 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 1 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.P89A007377.c100_79 (k : ℕ) (hk : 62588 ≤ k) (h : k % 100 = 79) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 1000 = 88 := by
    rw [show k = 100 * (k / 100 - 1) + 179 by omega]
    rw [show (1000 : ℕ) = 10 ^ 3 by norm_num, OMA.P89A007377.period 3 100 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 3 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 3 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 100 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 2 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, hd] at this

lemma OMA.P89A007377.c100_82 (k : ℕ) (hk : 62588 ≤ k) (h : k % 100 = 82) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 1000 = 704 := by
    rw [show k = 100 * (k / 100 - 1) + 182 by omega]
    rw [show (1000 : ℕ) = 10 ^ 3 by norm_num, OMA.P89A007377.period 3 100 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 3 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 3 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 10 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 1 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.P89A007377.c100_83 (k : ℕ) (hk : 62588 ≤ k) (h : k % 100 = 83) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 1000 = 408 := by
    rw [show k = 100 * (k / 100 - 1) + 183 by omega]
    rw [show (1000 : ℕ) = 10 ^ 3 by norm_num, OMA.P89A007377.period 3 100 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 3 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 3 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 10 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 1 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 1 = 10 by norm_num, hd] at this

lemma OMA.P89A007377.c100_88 (k : ℕ) (hk : 62588 ≤ k) (h : k % 100 = 88) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 1000 = 56 := by
    rw [show k = 100 * (k / 100 - 1) + 188 by omega]
    rw [show (1000 : ℕ) = 10 ^ 3 by norm_num, OMA.P89A007377.period 3 100 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 3 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 3 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 100 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 2 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 2 = 100 by norm_num, hd] at this

lemma OMA.P89A007377.c500_7 (k : ℕ) (hk : 62588 ≤ k) (h : k % 500 = 7) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 10000 = 128 := by
    rw [show k = 500 * (k / 500 - 1) + 507 by omega]
    rw [show (10000 : ℕ) = 10 ^ 4 by norm_num, OMA.P89A007377.period 4 500 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 4 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 4 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 1000 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 3 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A007377.c500_8 (k : ℕ) (hk : 62588 ≤ k) (h : k % 500 = 8) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 10000 = 256 := by
    rw [show k = 500 * (k / 500 - 1) + 508 by omega]
    rw [show (10000 : ℕ) = 10 ^ 4 by norm_num, OMA.P89A007377.period 4 500 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 4 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 4 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 1000 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 3 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A007377.c500_9 (k : ℕ) (hk : 62588 ≤ k) (h : k % 500 = 9) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 10000 = 512 := by
    rw [show k = 500 * (k / 500 - 1) + 509 by omega]
    rw [show (10000 : ℕ) = 10 ^ 4 by norm_num, OMA.P89A007377.period 4 500 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 4 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 4 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 1000 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 3 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A007377.c500_29 (k : ℕ) (hk : 62588 ≤ k) (h : k % 500 = 29) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 10000 = 912 := by
    rw [show k = 500 * (k / 500 - 1) + 529 by omega]
    rw [show (10000 : ℕ) = 10 ^ 4 by norm_num, OMA.P89A007377.period 4 500 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 4 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 4 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 1000 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 3 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A007377.c500_48 (k : ℕ) (hk : 62588 ≤ k) (h : k % 500 = 48) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 10000 = 656 := by
    rw [show k = 500 * (k / 500 - 1) + 548 by omega]
    rw [show (10000 : ℕ) = 10 ^ 4 by norm_num, OMA.P89A007377.period 4 500 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 4 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 4 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 1000 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 3 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A007377.c500_52 (k : ℕ) (hk : 62588 ≤ k) (h : k % 500 = 52) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 10000 = 496 := by
    rw [show k = 500 * (k / 500 - 1) + 552 by omega]
    rw [show (10000 : ℕ) = 10 ^ 4 by norm_num, OMA.P89A007377.period 4 500 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 4 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 4 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 1000 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 3 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A007377.c500_53 (k : ℕ) (hk : 62588 ≤ k) (h : k % 500 = 53) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 10000 = 992 := by
    rw [show k = 500 * (k / 500 - 1) + 553 by omega]
    rw [show (10000 : ℕ) = 10 ^ 4 by norm_num, OMA.P89A007377.period 4 500 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 4 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 4 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 1000 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 3 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A007377.c500_87 (k : ℕ) (hk : 62588 ≤ k) (h : k % 500 = 87) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 10000 = 528 := by
    rw [show k = 500 * (k / 500 - 1) + 587 by omega]
    rw [show (10000 : ℕ) = 10 ^ 4 by norm_num, OMA.P89A007377.period 4 500 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 4 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 4 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 1000 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 3 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A007377.c500_96 (k : ℕ) (hk : 62588 ≤ k) (h : k % 500 = 96) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 10000 = 336 := by
    rw [show k = 500 * (k / 500 - 1) + 596 by omega]
    rw [show (10000 : ℕ) = 10 ^ 4 by norm_num, OMA.P89A007377.period 4 500 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 4 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 4 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 1000 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 3 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A007377.c500_97 (k : ℕ) (hk : 62588 ≤ k) (h : k % 500 = 97) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 10000 = 672 := by
    rw [show k = 500 * (k / 500 - 1) + 597 by omega]
    rw [show (10000 : ℕ) = 10 ^ 4 by norm_num, OMA.P89A007377.period 4 500 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 4 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 4 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 1000 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 3 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A007377.c500_101 (k : ℕ) (hk : 62588 ≤ k) (h : k % 500 = 101) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 10000 = 752 := by
    rw [show k = 500 * (k / 500 - 1) + 601 by omega]
    rw [show (10000 : ℕ) = 10 ^ 4 by norm_num, OMA.P89A007377.period 4 500 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 4 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 4 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 1000 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 3 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A007377.c500_113 (k : ℕ) (hk : 62588 ≤ k) (h : k % 500 = 113) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 10000 = 192 := by
    rw [show k = 500 * (k / 500 - 1) + 613 by omega]
    rw [show (10000 : ℕ) = 10 ^ 4 by norm_num, OMA.P89A007377.period 4 500 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 4 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 4 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 1000 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 3 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A007377.c500_114 (k : ℕ) (hk : 62588 ≤ k) (h : k % 500 = 114) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 10000 = 384 := by
    rw [show k = 500 * (k / 500 - 1) + 614 by omega]
    rw [show (10000 : ℕ) = 10 ^ 4 by norm_num, OMA.P89A007377.period 4 500 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 4 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 4 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 1000 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 3 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A007377.c500_115 (k : ℕ) (hk : 62588 ≤ k) (h : k % 500 = 115) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 10000 = 768 := by
    rw [show k = 500 * (k / 500 - 1) + 615 by omega]
    rw [show (10000 : ℕ) = 10 ^ 4 by norm_num, OMA.P89A007377.period 4 500 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 4 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 4 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 1000 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 3 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A007377.c500_138 (k : ℕ) (hk : 62588 ≤ k) (h : k % 500 = 138) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 10000 = 944 := by
    rw [show k = 500 * (k / 500 - 1) + 638 by omega]
    rw [show (10000 : ℕ) = 10 ^ 4 by norm_num, OMA.P89A007377.period 4 500 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 4 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 4 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 1000 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 3 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A007377.c500_144 (k : ℕ) (hk : 62588 ≤ k) (h : k % 500 = 144) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 10000 = 416 := by
    rw [show k = 500 * (k / 500 - 1) + 644 by omega]
    rw [show (10000 : ℕ) = 10 ^ 4 by norm_num, OMA.P89A007377.period 4 500 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 4 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 4 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 1000 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 3 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A007377.c500_145 (k : ℕ) (hk : 62588 ≤ k) (h : k % 500 = 145) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 10000 = 832 := by
    rw [show k = 500 * (k / 500 - 1) + 645 by omega]
    rw [show (10000 : ℕ) = 10 ^ 4 by norm_num, OMA.P89A007377.period 4 500 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 4 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 4 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 1000 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 3 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A007377.c500_166 (k : ℕ) (hk : 62588 ≤ k) (h : k % 500 = 166) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 10000 = 464 := by
    rw [show k = 500 * (k / 500 - 1) + 666 by omega]
    rw [show (10000 : ℕ) = 10 ^ 4 by norm_num, OMA.P89A007377.period 4 500 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 4 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 4 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 1000 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 3 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A007377.c500_167 (k : ℕ) (hk : 62588 ≤ k) (h : k % 500 = 167) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 10000 = 928 := by
    rw [show k = 500 * (k / 500 - 1) + 667 by omega]
    rw [show (10000 : ℕ) = 10 ^ 4 by norm_num, OMA.P89A007377.period 4 500 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 4 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 4 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 1000 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 3 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A007377.c500_177 (k : ℕ) (hk : 62588 ≤ k) (h : k % 500 = 177) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 10000 = 272 := by
    rw [show k = 500 * (k / 500 - 1) + 677 by omega]
    rw [show (10000 : ℕ) = 10 ^ 4 by norm_num, OMA.P89A007377.period 4 500 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 4 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 4 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 1000 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 3 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A007377.c500_178 (k : ℕ) (hk : 62588 ≤ k) (h : k % 500 = 178) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 10000 = 544 := by
    rw [show k = 500 * (k / 500 - 1) + 678 by omega]
    rw [show (10000 : ℕ) = 10 ^ 4 by norm_num, OMA.P89A007377.period 4 500 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 4 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 4 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 1000 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 3 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A007377.c500_199 (k : ℕ) (hk : 62588 ≤ k) (h : k % 500 = 199) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 10000 = 688 := by
    rw [show k = 500 * (k / 500 - 1) + 699 by omega]
    rw [show (10000 : ℕ) = 10 ^ 4 by norm_num, OMA.P89A007377.period 4 500 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 4 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 4 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 1000 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 3 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A007377.c500_218 (k : ℕ) (hk : 62588 ≤ k) (h : k % 500 = 218) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 10000 = 144 := by
    rw [show k = 500 * (k / 500 - 1) + 718 by omega]
    rw [show (10000 : ℕ) = 10 ^ 4 by norm_num, OMA.P89A007377.period 4 500 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 4 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 4 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 1000 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 3 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A007377.c500_219 (k : ℕ) (hk : 62588 ≤ k) (h : k % 500 = 219) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 10000 = 288 := by
    rw [show k = 500 * (k / 500 - 1) + 719 by omega]
    rw [show (10000 : ℕ) = 10 ^ 4 by norm_num, OMA.P89A007377.period 4 500 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 4 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 4 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 1000 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 3 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A007377.c500_220 (k : ℕ) (hk : 62588 ≤ k) (h : k % 500 = 220) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 10000 = 576 := by
    rw [show k = 500 * (k / 500 - 1) + 720 by omega]
    rw [show (10000 : ℕ) = 10 ^ 4 by norm_num, OMA.P89A007377.period 4 500 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 4 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 4 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 1000 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 3 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A007377.c500_250 (k : ℕ) (hk : 62588 ≤ k) (h : k % 500 = 250) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 10000 = 624 := by
    rw [show k = 500 * (k / 500 - 1) + 750 by omega]
    rw [show (10000 : ℕ) = 10 ^ 4 by norm_num, OMA.P89A007377.period 4 500 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 4 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 4 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 1000 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 3 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A007377.c500_284 (k : ℕ) (hk : 62588 ≤ k) (h : k % 500 = 284) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 10000 = 816 := by
    rw [show k = 500 * (k / 500 - 1) + 784 by omega]
    rw [show (10000 : ℕ) = 10 ^ 4 by norm_num, OMA.P89A007377.period 4 500 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 4 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 4 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 1000 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 3 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A007377.c500_325 (k : ℕ) (hk : 62588 ≤ k) (h : k % 500 = 325) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 10000 = 432 := by
    rw [show k = 500 * (k / 500 - 1) + 825 by omega]
    rw [show (10000 : ℕ) = 10 ^ 4 by norm_num, OMA.P89A007377.period 4 500 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 4 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 4 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 1000 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 3 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A007377.c500_326 (k : ℕ) (hk : 62588 ≤ k) (h : k % 500 = 326) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 10000 = 864 := by
    rw [show k = 500 * (k / 500 - 1) + 826 by omega]
    rw [show (10000 : ℕ) = 10 ^ 4 by norm_num, OMA.P89A007377.period 4 500 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 4 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 4 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 1000 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 3 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A007377.c500_333 (k : ℕ) (hk : 62588 ≤ k) (h : k % 500 = 333) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 10000 = 592 := by
    rw [show k = 500 * (k / 500 - 1) + 833 by omega]
    rw [show (10000 : ℕ) = 10 ^ 4 by norm_num, OMA.P89A007377.period 4 500 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 4 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 4 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 1000 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 3 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A007377.c500_371 (k : ℕ) (hk : 62588 ≤ k) (h : k % 500 = 371) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 10000 = 848 := by
    rw [show k = 500 * (k / 500 - 1) + 871 by omega]
    rw [show (10000 : ℕ) = 10 ^ 4 by norm_num, OMA.P89A007377.period 4 500 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 4 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 4 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 1000 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 3 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A007377.c500_435 (k : ℕ) (hk : 62588 ≤ k) (h : k % 500 = 435) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 10000 = 368 := by
    rw [show k = 500 * (k / 500 - 1) + 935 by omega]
    rw [show (10000 : ℕ) = 10 ^ 4 by norm_num, OMA.P89A007377.period 4 500 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 4 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 4 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 1000 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 3 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A007377.c500_436 (k : ℕ) (hk : 62588 ≤ k) (h : k % 500 = 436) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 10000 = 736 := by
    rw [show k = 500 * (k / 500 - 1) + 936 by omega]
    rw [show (10000 : ℕ) = 10 ^ 4 by norm_num, OMA.P89A007377.period 4 500 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 4 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 4 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 1000 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 3 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A007377.c500_460 (k : ℕ) (hk : 62588 ≤ k) (h : k % 500 = 460) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 10000 = 976 := by
    rw [show k = 500 * (k / 500 - 1) + 960 by omega]
    rw [show (10000 : ℕ) = 10 ^ 4 by norm_num, OMA.P89A007377.period 4 500 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 4 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 4 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 1000 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 3 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A007377.c500_474 (k : ℕ) (hk : 62588 ≤ k) (h : k % 500 = 474) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 10000 = 784 := by
    rw [show k = 500 * (k / 500 - 1) + 974 by omega]
    rw [show (10000 : ℕ) = 10 ^ 4 by norm_num, OMA.P89A007377.period 4 500 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 4 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 4 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 1000 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 3 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A007377.c500_480 (k : ℕ) (hk : 62588 ≤ k) (h : k % 500 = 480) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 10000 = 176 := by
    rw [show k = 500 * (k / 500 - 1) + 980 by omega]
    rw [show (10000 : ℕ) = 10 ^ 4 by norm_num, OMA.P89A007377.period 4 500 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 4 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 4 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 1000 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 3 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A007377.c500_481 (k : ℕ) (hk : 62588 ≤ k) (h : k % 500 = 481) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 10000 = 352 := by
    rw [show k = 500 * (k / 500 - 1) + 981 by omega]
    rw [show (10000 : ℕ) = 10 ^ 4 by norm_num, OMA.P89A007377.period 4 500 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 4 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 4 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 1000 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 3 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A007377.c500_489 (k : ℕ) (hk : 62588 ≤ k) (h : k % 500 = 489) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 10000 = 112 := by
    rw [show k = 500 * (k / 500 - 1) + 989 by omega]
    rw [show (10000 : ℕ) = 10 ^ 4 by norm_num, OMA.P89A007377.period 4 500 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 4 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 4 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 1000 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 3 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A007377.c500_490 (k : ℕ) (hk : 62588 ≤ k) (h : k % 500 = 490) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 10000 = 224 := by
    rw [show k = 500 * (k / 500 - 1) + 990 by omega]
    rw [show (10000 : ℕ) = 10 ^ 4 by norm_num, OMA.P89A007377.period 4 500 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 4 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 4 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 1000 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 3 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A007377.c500_491 (k : ℕ) (hk : 62588 ≤ k) (h : k % 500 = 491) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 10000 = 448 := by
    rw [show k = 500 * (k / 500 - 1) + 991 by omega]
    rw [show (10000 : ℕ) = 10 ^ 4 by norm_num, OMA.P89A007377.period 4 500 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 4 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 4 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 1000 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 3 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.P89A007377.c500_492 (k : ℕ) (hk : 62588 ≤ k) (h : k % 500 = 492) : 0 ∈ Nat.digits 10 (2 ^ k) := by
  have ht : 2 ^ k % 10000 = 896 := by
    rw [show k = 500 * (k / 500 - 1) + 992 by omega]
    rw [show (10000 : ℕ) = 10 ^ 4 by norm_num, OMA.P89A007377.period 4 500 (by decide +kernel) _ (by norm_num)]
    decide +kernel
  have hbig : 10 ^ 4 ≤ 2 ^ k := le_trans (by norm_num : 10 ^ 4 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by norm_num) (by omega))
  generalize 2 ^ k = x at ht hbig
  have hd : x / 1000 % 10 = 0 := by omega
  have := OMA.P89A007377.digit 3 x (Nat.div_pos (le_trans (by norm_num) hbig) (by norm_num))
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a007377_R1_H1_R1.H2 := by
  intro k hk _ hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact OMA.P89A007377.c500_7 k hk h
  · exact OMA.P89A007377.c500_8 k hk h
  · exact OMA.P89A007377.c500_9 k hk h
  · exact OMA.P89A007377.c500_29 k hk h
  · exact OMA.P89A007377.c500_48 k hk h
  · exact OMA.P89A007377.c500_52 k hk h
  · exact OMA.P89A007377.c500_53 k hk h
  · exact OMA.P89A007377.c500_87 k hk h
  · exact OMA.P89A007377.c500_96 k hk h
  · exact OMA.P89A007377.c500_97 k hk h
  · exact OMA.P89A007377.c500_101 k hk h
  · exact OMA.P89A007377.c500_113 k hk h
  · exact OMA.P89A007377.c500_114 k hk h
  · exact OMA.P89A007377.c500_115 k hk h
  · exact OMA.P89A007377.c500_138 k hk h
  · exact OMA.P89A007377.c500_144 k hk h
  · exact OMA.P89A007377.c500_145 k hk h
  · exact OMA.P89A007377.c500_166 k hk h
  · exact OMA.P89A007377.c500_167 k hk h
  · exact OMA.P89A007377.c500_177 k hk h
  · exact OMA.P89A007377.c500_178 k hk h
  · exact OMA.P89A007377.c500_199 k hk h
  · exact OMA.P89A007377.c500_218 k hk h
  · exact OMA.P89A007377.c500_219 k hk h
  · exact OMA.P89A007377.c500_220 k hk h
  · exact OMA.P89A007377.c500_250 k hk h
  · exact OMA.P89A007377.c500_284 k hk h
  · exact OMA.P89A007377.c500_325 k hk h
  · exact OMA.P89A007377.c500_326 k hk h
  · exact OMA.P89A007377.c500_333 k hk h
  · exact OMA.P89A007377.c500_371 k hk h
  · exact OMA.P89A007377.c500_435 k hk h
  · exact OMA.P89A007377.c500_436 k hk h
  · exact OMA.P89A007377.c500_460 k hk h
  · exact OMA.P89A007377.c500_474 k hk h
  · exact OMA.P89A007377.c500_480 k hk h
  · exact OMA.P89A007377.c500_481 k hk h
  · exact OMA.P89A007377.c500_489 k hk h
  · exact OMA.P89A007377.c500_490 k hk h
  · exact OMA.P89A007377.c500_491 k hk h
  · exact OMA.P89A007377.c500_492 k hk h
