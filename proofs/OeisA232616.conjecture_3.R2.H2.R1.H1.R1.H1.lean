import OMAReductions.R_OeisA232616_conjecture_3_R2_H2_R1_H1_R1
import Mathlib

/-! Modulo `8`: `a` even and `n ≥ 3` give `8 ∣ a^n`, so `b^2 ≡ t`; odd `t ≢ 1` is not a square mod `8`. -/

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

theorem OMA.solution : OMA.R_OeisA232616_conjecture_3_R2_H2_R1_H1_R1.H1 := by
  intro d a b t hd ha hb ht hab n hn h2 h8 heq
  obtain ⟨_, htodd, h4, _⟩ := OMA.A232616c.n_facts d t hd ht hn
  have h8a : 8 ∣ a ^ n := by
    obtain ⟨k, rfl⟩ : 2 ∣ a := Nat.dvd_of_mod_eq_zero h2
    have : (2 * k) ^ 3 ∣ (2 * k) ^ n := pow_dvd_pow _ (by show 3 ≤ d ^ 2 * t; omega)
    exact Dvd.dvd.trans ⟨k ^ 3, by ring⟩ this
  have hm : (d ^ (n - 2) * a ^ n + t) % 8 = t % 8 := by
    obtain ⟨c, hc⟩ := h8a
    have : d ^ (n - 2) * a ^ n = 8 * (d ^ (n - 2) * c) := by rw [hc]; ring
    rw [this]
    generalize d ^ (n - 2) * c = m
    omega
  have sq : ∀ y < 8, y ^ 2 % 8 = 0 ∨ y ^ 2 % 8 = 1 ∨ y ^ 2 % 8 = 4 := by decide
  have hb2 := sq (b % 8) (Nat.mod_lt _ (by norm_num))
  rw [← Nat.pow_mod, ← heq, hm] at hb2
  omega
