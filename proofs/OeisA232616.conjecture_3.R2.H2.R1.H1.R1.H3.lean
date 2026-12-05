import OMAReductions.R_OeisA232616_conjecture_3_R2_H2_R1_H1_R1
import Mathlib

/-! Modulo `3`: `x^(2j+1) ≡ x` for every `x`, so `b^2 ≡ d a + t ≡ 2`, not a square. -/

lemma OMA.A232616c.oddpow (x j m : ℕ) (h : x ^ 2 % m = 1 % m) : x ^ (2 * j + 1) % m = x % m := by
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod (x ^ 2) j m, h, ← Nat.pow_mod, one_pow,
    ← Nat.mul_mod, one_mul]

lemma OMA.A232616c.n_facts (d t : ℕ) (hd : 1 < d) (ht : 0 < t) (hn : (d ^ 2 * t).Coprime 2) :
    d % 2 = 1 ∧ t % 2 = 1 ∧ 4 ≤ d ^ 2 * t ∧ (d ^ 2 * t) % 2 = 1 := by
  have h2 : (d ^ 2 * t) % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one (d ^ 2 * t) with h | h
    · have : 2 ∣ Nat.gcd (d ^ 2 * t) 2 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) dvd_rfl
      rw [hn] at this; omega
    · exact h
  have h4 : 4 ≤ d ^ 2 * t := by
    have : 4 ≤ d ^ 2 := by nlinarith
    nlinarith
  refine ⟨?_, ?_, h4, h2⟩
  · rcases Nat.mod_two_eq_zero_or_one d with h | h
    · exfalso
      have : 2 ∣ d ^ 2 * t := Dvd.dvd.mul_right (dvd_pow (Nat.dvd_of_mod_eq_zero h) (by norm_num)) t
      omega
    · exact h
  · rcases Nat.mod_two_eq_zero_or_one t with h | h
    · exfalso
      have : 2 ∣ d ^ 2 * t := Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero h) _
      omega
    · exact h

lemma OMA.A232616c.oddpow3 (x j : ℕ) : x ^ (2 * j + 1) % 3 = x % 3 := by
  rcases (by omega : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2) with h | h | h
  · have hx : 3 ∣ x := Nat.dvd_of_mod_eq_zero h
    rw [h]
    exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.trans hx (dvd_pow_self x (by omega)))
  · apply OMA.A232616c.oddpow; rw [Nat.pow_mod, h]
  · apply OMA.A232616c.oddpow; rw [Nat.pow_mod, h]

theorem OMA.solution : OMA.R_OeisA232616_conjecture_3_R2_H2_R1_H1_R1.H3 := by
  intro d a b t hd ha hb ht hab n hn h3 heq
  obtain ⟨_, _, h4, hnodd⟩ := OMA.A232616c.n_facts d t hd ht hn
  have e1 : d ^ (n - 2) % 3 = d % 3 := by
    have : n - 2 = 2 * ((n - 3) / 2) + 1 := by show d ^ 2 * t - 2 = _; omega
    rw [this]; exact OMA.A232616c.oddpow3 d _
  have e2 : a ^ n % 3 = a % 3 := by
    have : n = 2 * ((n - 1) / 2) + 1 := by show d ^ 2 * t = _; omega
    rw [this]; exact OMA.A232616c.oddpow3 a _
  have hm : (d ^ (n - 2) * a ^ n + t) % 3 = (d * a + t) % 3 := by
    rw [Nat.add_mod, Nat.mul_mod, e1, e2, ← Nat.mul_mod, ← Nat.add_mod]
  have sq : ∀ y < 3, y ^ 2 % 3 = 0 ∨ y ^ 2 % 3 = 1 := by decide
  have hb2 := sq (b % 3) (Nat.mod_lt _ (by norm_num))
  rw [← Nat.pow_mod, ← heq, hm] at hb2
  omega
