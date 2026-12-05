import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1
import Mathlib

/-! Modulo `13`: fourth powers are `0, 1, 3, 9`, and `a, b` are not both divisible by `13`, so
`a^4 + b^4 ∉ {0, 7, 8, 11}`. -/

lemma OMA.BealR1H2H1.sum4_mod13 (a b : ℕ) (hab : a.Coprime b) :
    ¬ ((a ^ 4 + b ^ 4) % 13 = 0 ∨ (a ^ 4 + b ^ 4) % 13 = 7 ∨
      (a ^ 4 + b ^ 4) % 13 = 8 ∨ (a ^ 4 + b ^ 4) % 13 = 11) := by
  have hn : ¬ (a % 13 = 0 ∧ b % 13 = 0) := by
    rintro ⟨h1, h2⟩
    have : 13 ∣ Nat.gcd a b := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h1) (Nat.dvd_of_mod_eq_zero h2)
    rw [hab] at this
    omega
  have key : ∀ x < 13, ∀ y < 13, ¬ (x = 0 ∧ y = 0) →
      ¬ ((x ^ 4 + y ^ 4) % 13 = 0 ∨ (x ^ 4 + y ^ 4) % 13 = 7 ∨
        (x ^ 4 + y ^ 4) % 13 = 8 ∨ (x ^ 4 + y ^ 4) % 13 = 11) := by decide +kernel
  have e : (a ^ 4 + b ^ 4) % 13 = ((a % 13) ^ 4 + (b % 13) ^ 4) % 13 := by
    rw [Nat.add_mod, Nat.pow_mod, Nat.pow_mod b, ← Nat.add_mod]
  rw [e]
  exact key _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num)) hn

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1.H3 := by
  intro a b c r _ _ _ _ _ hab hc heq
  have := OMA.BealR1H2H1.sum4_mod13 a b hab
  rw [heq] at this
  exact this hc
