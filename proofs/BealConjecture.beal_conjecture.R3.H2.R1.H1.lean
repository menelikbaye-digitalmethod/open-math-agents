import OMAReductions.R_BealConjecture_beal_conjecture_R3_H2_R1
import Mathlib

/-! Modulo `16`: fourth powers are `0` (even) or `1` (odd), and `a, b` are not both even, so
`a^4 + b^4 ≡ 1, 2`; while `c ≡ 9` and odd `r` give `c^r ≡ 9`. -/

lemma OMA.BealR3H2.sum4_mod16 (a b : ℕ) (hab : a.Coprime b) :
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

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H2_R1.H1 := by
  intro a b c r _ _ _ hab _ hr _ hc heq
  obtain ⟨k, rfl⟩ := hr
  have hz : c ^ (2 * k + 1) % 16 = 9 := by
    rw [Nat.pow_mod, hc, pow_succ, pow_mul]
    norm_num [Nat.mul_mod, Nat.pow_mod]
  have := OMA.BealR3H2.sum4_mod16 a b hab
  rw [heq] at this
  omega
