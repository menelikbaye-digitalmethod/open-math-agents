import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1
import Mathlib

/-! Modulo `5`: fourth powers are `0` or `1`, and `a, b` are not both divisible by `5`, so
`a^4 + b^4 ≡ 1, 2`. -/

lemma OMA.BealR1H2H1.sum4_mod5 (a b : ℕ) (hab : a.Coprime b) :
    (a ^ 4 + b ^ 4) % 5 = 1 ∨ (a ^ 4 + b ^ 4) % 5 = 2 := by
  have hn : ¬ (a % 5 = 0 ∧ b % 5 = 0) := by
    rintro ⟨h1, h2⟩
    have : 5 ∣ Nat.gcd a b := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h1) (Nat.dvd_of_mod_eq_zero h2)
    rw [hab] at this
    omega
  have key : ∀ x < 5, ∀ y < 5, ¬ (x = 0 ∧ y = 0) →
      (x ^ 4 + y ^ 4) % 5 = 1 ∨ (x ^ 4 + y ^ 4) % 5 = 2 := by decide +kernel
  have e : (a ^ 4 + b ^ 4) % 5 = ((a % 5) ^ 4 + (b % 5) ^ 4) % 5 := by
    rw [Nat.add_mod, Nat.pow_mod, Nat.pow_mod b, ← Nat.add_mod]
  rw [e]
  exact key _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num)) hn

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1.H2 := by
  intro a b c r _ _ _ _ _ hab hc heq
  have := OMA.BealR1H2H1.sum4_mod5 a b hab
  rw [heq] at this
  omega
