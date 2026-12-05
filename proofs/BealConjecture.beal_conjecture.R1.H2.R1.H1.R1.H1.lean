import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1
import Mathlib

/-! Modulo `16`: coprime `A, B` give `A^4 + B^4 ≡ 1, 2`. Even `C` gives `8 ∣ C^p`. For odd `C`,
`C^4 ≡ 1`, so `C^p ≡ C` or `C^3`, and the only odd residue with `x ≡ 1` or `x^3 ≡ 1` is `1`. -/

lemma OMA.BealR1H2H1.sum4_mod16 (a b : ℕ) (hab : a.Coprime b) :
    (a ^ 4 + b ^ 4) % 16 = 1 ∨ (a ^ 4 + b ^ 4) % 16 = 2 := by
  have hn : ¬ (a % 2 = 0 ∧ b % 2 = 0) := by
    rintro ⟨h1, h2⟩
    have : 2 ∣ Nat.gcd a b := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h1) (Nat.dvd_of_mod_eq_zero h2)
    rw [hab] at this
    omega
  have key : ∀ x < 16, ∀ y < 16, ¬ (x % 2 = 0 ∧ y % 2 = 0) →
      (x ^ 4 + y ^ 4) % 16 = 1 ∨ (x ^ 4 + y ^ 4) % 16 = 2 := by decide +kernel
  have e : (a ^ 4 + b ^ 4) % 16 = ((a % 16) ^ 4 + (b % 16) ^ 4) % 16 := by
    rw [Nat.add_mod, Nat.pow_mod, Nat.pow_mod b, ← Nat.add_mod]
  rw [e]
  exact key _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num)) (by omega)

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro A B C p _ _ _ hp hpp hab hc heq
  have s := OMA.BealR1H2H1.sum4_mod16 A B hab
  rw [heq] at s
  rcases Nat.even_or_odd C with ⟨k, hk⟩ | hodd
  · have h8 : 8 ∣ C ^ p := by
      have : C ^ 3 ∣ C ^ p := pow_dvd_pow C (by omega)
      refine Dvd.dvd.trans ⟨k ^ 3, ?_⟩ this
      rw [hk]; ring
    obtain ⟨c, hc8⟩ := h8
    omega
  · have hpo : p % 2 = 1 := by
      by_contra hne
      rcases hpp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega : p % 2 = 0)) with h | h
      all_goals omega
    have hCo : C % 2 = 1 := Nat.odd_iff.mp hodd
    have h4 : C ^ 4 % 16 = 1 := by
      have k4 : ∀ x < 16, x % 2 = 1 → x ^ 4 % 16 = 1 := by decide
      rw [Nat.pow_mod]; exact k4 _ (Nat.mod_lt _ (by norm_num)) (by omega)
    have k3 : ∀ x < 16, x % 2 = 1 → x ≠ 1 → x % 16 ≠ 1 ∧ x % 16 ≠ 2 ∧
        x ^ 3 % 16 ≠ 1 ∧ x ^ 3 % 16 ≠ 2 := by decide
    have hx := k3 (C % 16) (Nat.mod_lt _ (by norm_num)) (by omega) hc
    rw [Nat.mod_mod] at hx
    rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h | h
    · have : C ^ p = (C ^ 4) ^ (p / 4) * C := by
        rw [← pow_mul, ← pow_succ]; congr 1; omega
      rw [this, Nat.mul_mod, Nat.pow_mod, h4, one_pow] at s
      norm_num at s
      omega
    · have : C ^ p = (C ^ 4) ^ (p / 4) * C ^ 3 := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      rw [this, Nat.mul_mod, Nat.pow_mod, h4, one_pow, Nat.pow_mod C 3] at s
      norm_num at s
      omega
