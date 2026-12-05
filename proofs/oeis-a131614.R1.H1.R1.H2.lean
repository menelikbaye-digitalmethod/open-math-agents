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

lemma OMA.A131614.c500_15 (k : ℕ) (h : k % 500 = 15) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 8907 := by
    rw [show k = 500 * (k / 500) + 15 by omega, OMA.A131614.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 8 := by omega
  have := OMA.A131614.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.A131614.c500_26 (k : ℕ) (h : k % 500 = 26) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 8329 := by
    rw [show k = 500 * (k / 500) + 26 by omega, OMA.A131614.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 8 := by omega
  have := OMA.A131614.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.A131614.c500_45 (k : ℕ) (h : k % 500 = 45) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 8643 := by
    rw [show k = 500 * (k / 500) + 45 by omega, OMA.A131614.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 8 := by omega
  have := OMA.A131614.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.A131614.c500_82 (k : ℕ) (h : k % 500 = 82) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 8409 := by
    rw [show k = 500 * (k / 500) + 82 by omega, OMA.A131614.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 8 := by omega
  have := OMA.A131614.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.A131614.c500_97 (k : ℕ) (h : k % 500 = 97) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 8963 := by
    rw [show k = 500 * (k / 500) + 97 by omega, OMA.A131614.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 8 := by omega
  have := OMA.A131614.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.A131614.c500_102 (k : ℕ) (h : k % 500 = 102) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 8009 := by
    rw [show k = 500 * (k / 500) + 102 by omega, OMA.A131614.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 8 := by omega
  have := OMA.A131614.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.A131614.c500_106 (k : ℕ) (h : k % 500 = 106) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 8729 := by
    rw [show k = 500 * (k / 500) + 106 by omega, OMA.A131614.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 8 := by omega
  have := OMA.A131614.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.A131614.c500_108 (k : ℕ) (h : k % 500 = 108) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 8561 := by
    rw [show k = 500 * (k / 500) + 108 by omega, OMA.A131614.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 8 := by omega
  have := OMA.A131614.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.A131614.c500_116 (k : ℕ) (h : k % 500 = 116) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 8721 := by
    rw [show k = 500 * (k / 500) + 116 by omega, OMA.A131614.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 8 := by omega
  have := OMA.A131614.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.A131614.c500_150 (k : ℕ) (h : k % 500 = 150) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 8249 := by
    rw [show k = 500 * (k / 500) + 150 by omega, OMA.A131614.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 8 := by omega
  have := OMA.A131614.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.A131614.c500_154 (k : ℕ) (h : k % 500 = 154) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 8169 := by
    rw [show k = 500 * (k / 500) + 154 by omega, OMA.A131614.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 8 := by omega
  have := OMA.A131614.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.A131614.c500_191 (k : ℕ) (h : k % 500 = 191) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 8347 := by
    rw [show k = 500 * (k / 500) + 191 by omega, OMA.A131614.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 8 := by omega
  have := OMA.A131614.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.A131614.c500_196 (k : ℕ) (h : k % 500 = 196) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 8321 := by
    rw [show k = 500 * (k / 500) + 196 by omega, OMA.A131614.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 8 := by omega
  have := OMA.A131614.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.A131614.c500_203 (k : ℕ) (h : k % 500 = 203) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 8027 := by
    rw [show k = 500 * (k / 500) + 203 by omega, OMA.A131614.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 8 := by omega
  have := OMA.A131614.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.A131614.c500_214 (k : ℕ) (h : k % 500 = 214) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 8969 := by
    rw [show k = 500 * (k / 500) + 214 by omega, OMA.A131614.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 8 := by omega
  have := OMA.A131614.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.A131614.c500_220 (k : ℕ) (h : k % 500 = 220) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 8401 := by
    rw [show k = 500 * (k / 500) + 220 by omega, OMA.A131614.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 8 := by omega
  have := OMA.A131614.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.A131614.c500_228 (k : ℕ) (h : k % 500 = 228) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 8961 := by
    rw [show k = 500 * (k / 500) + 228 by omega, OMA.A131614.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 8 := by omega
  have := OMA.A131614.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.A131614.c500_241 (k : ℕ) (h : k % 500 = 241) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 8403 := by
    rw [show k = 500 * (k / 500) + 241 by omega, OMA.A131614.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 8 := by omega
  have := OMA.A131614.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.A131614.c500_251 (k : ℕ) (h : k % 500 = 251) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 8747 := by
    rw [show k = 500 * (k / 500) + 251 by omega, OMA.A131614.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 8 := by omega
  have := OMA.A131614.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.A131614.c500_253 (k : ℕ) (h : k % 500 = 253) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 8723 := by
    rw [show k = 500 * (k / 500) + 253 by omega, OMA.A131614.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 8 := by omega
  have := OMA.A131614.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.A131614.c500_255 (k : ℕ) (h : k % 500 = 255) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 8507 := by
    rw [show k = 500 * (k / 500) + 255 by omega, OMA.A131614.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 8 := by omega
  have := OMA.A131614.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.A131614.c500_299 (k : ℕ) (h : k % 500 = 299) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 8667 := by
    rw [show k = 500 * (k / 500) + 299 by omega, OMA.A131614.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 8 := by omega
  have := OMA.A131614.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.A131614.c500_301 (k : ℕ) (h : k % 500 = 301) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 8003 := by
    rw [show k = 500 * (k / 500) + 301 by omega, OMA.A131614.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 8 := by omega
  have := OMA.A131614.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.A131614.c500_305 (k : ℕ) (h : k % 500 = 305) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 8243 := by
    rw [show k = 500 * (k / 500) + 305 by omega, OMA.A131614.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 8 := by omega
  have := OMA.A131614.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.A131614.c500_317 (k : ℕ) (h : k % 500 = 317) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 8163 := by
    rw [show k = 500 * (k / 500) + 317 by omega, OMA.A131614.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 8 := by omega
  have := OMA.A131614.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.A131614.c500_330 (k : ℕ) (h : k % 500 = 330) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 8649 := by
    rw [show k = 500 * (k / 500) + 330 by omega, OMA.A131614.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 8 := by omega
  have := OMA.A131614.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.A131614.c500_339 (k : ℕ) (h : k % 500 = 339) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 8267 := by
    rw [show k = 500 * (k / 500) + 339 by omega, OMA.A131614.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 8 := by omega
  have := OMA.A131614.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.A131614.c500_352 (k : ℕ) (h : k % 500 = 352) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 8241 := by
    rw [show k = 500 * (k / 500) + 352 by omega, OMA.A131614.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 8 := by omega
  have := OMA.A131614.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.A131614.c500_363 (k : ℕ) (h : k % 500 = 363) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 8427 := by
    rw [show k = 500 * (k / 500) + 363 by omega, OMA.A131614.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 8 := by omega
  have := OMA.A131614.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.A131614.c500_372 (k : ℕ) (h : k % 500 = 372) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 8641 := by
    rw [show k = 500 * (k / 500) + 372 by omega, OMA.A131614.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 8 := by omega
  have := OMA.A131614.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.A131614.c500_400 (k : ℕ) (h : k % 500 = 400) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 8001 := by
    rw [show k = 500 * (k / 500) + 400 by omega, OMA.A131614.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 8 := by omega
  have := OMA.A131614.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.A131614.c500_413 (k : ℕ) (h : k % 500 = 413) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 8323 := by
    rw [show k = 500 * (k / 500) + 413 by omega, OMA.A131614.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 8 := by omega
  have := OMA.A131614.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.A131614.c500_434 (k : ℕ) (h : k % 500 = 434) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 8569 := by
    rw [show k = 500 * (k / 500) + 434 by omega, OMA.A131614.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 8 := by omega
  have := OMA.A131614.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.A131614.c500_457 (k : ℕ) (h : k % 500 = 457) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 8563 := by
    rw [show k = 500 * (k / 500) + 457 by omega, OMA.A131614.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 8 := by omega
  have := OMA.A131614.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.A131614.c500_488 (k : ℕ) (h : k % 500 = 488) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 8161 := by
    rw [show k = 500 * (k / 500) + 488 by omega, OMA.A131614.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 8 := by omega
  have := OMA.A131614.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

lemma OMA.A131614.c500_495 (k : ℕ) (h : k % 500 = 495) : 8 ∈ Nat.digits 10 (3 ^ k) := by
  have ht : 3 ^ k % 10000 = 8107 := by
    rw [show k = 500 * (k / 500) + 495 by omega, OMA.A131614.period 500 10000 _ _ (by decide +kernel)]
    decide +kernel
  generalize 3 ^ k = x at ht
  have hd : x / 1000 % 10 = 8 := by omega
  have := OMA.A131614.digit 3 x (by norm_num; omega)
  rwa [show (10 : ℕ) ^ 3 = 1000 by norm_num, hd] at this

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a131614_R1_H1_R1.H2 := by
  intro k _ _ hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact OMA.A131614.c500_15 k h
  · exact OMA.A131614.c500_26 k h
  · exact OMA.A131614.c500_45 k h
  · exact OMA.A131614.c500_82 k h
  · exact OMA.A131614.c500_97 k h
  · exact OMA.A131614.c500_102 k h
  · exact OMA.A131614.c500_106 k h
  · exact OMA.A131614.c500_108 k h
  · exact OMA.A131614.c500_116 k h
  · exact OMA.A131614.c500_150 k h
  · exact OMA.A131614.c500_154 k h
  · exact OMA.A131614.c500_191 k h
  · exact OMA.A131614.c500_196 k h
  · exact OMA.A131614.c500_203 k h
  · exact OMA.A131614.c500_214 k h
  · exact OMA.A131614.c500_220 k h
  · exact OMA.A131614.c500_228 k h
  · exact OMA.A131614.c500_241 k h
  · exact OMA.A131614.c500_251 k h
  · exact OMA.A131614.c500_253 k h
  · exact OMA.A131614.c500_255 k h
  · exact OMA.A131614.c500_299 k h
  · exact OMA.A131614.c500_301 k h
  · exact OMA.A131614.c500_305 k h
  · exact OMA.A131614.c500_317 k h
  · exact OMA.A131614.c500_330 k h
  · exact OMA.A131614.c500_339 k h
  · exact OMA.A131614.c500_352 k h
  · exact OMA.A131614.c500_363 k h
  · exact OMA.A131614.c500_372 k h
  · exact OMA.A131614.c500_400 k h
  · exact OMA.A131614.c500_413 k h
  · exact OMA.A131614.c500_434 k h
  · exact OMA.A131614.c500_457 k h
  · exact OMA.A131614.c500_488 k h
  · exact OMA.A131614.c500_495 k h
