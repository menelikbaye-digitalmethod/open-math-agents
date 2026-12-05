import OMAReductions.R_OeisA215926_conjecture_1_R1_H1_R1
import Mathlib
/-!
# A215926, step `OeisA215926.conjecture_1.R1.H1.R1.H2` (odd square, at least five prime factors): a local congruence
Write `n = p^e m` with `p ∤ m` for a prime `p ∣ n`. Since `σ` is multiplicative and
`σ(p^e) = 1 + p + ⋯ + p^e ≡ 1 (mod p)`, `σ(n) ≡ σ(m) (mod p)`; and `1 + σ(k) = 2k` with `p ∣ n` forces
`σ(m) + 1 ≡ 0 (mod p)`.
* `H1`: some prime `p ∣ n` fails this congruence (proved);
* `H2`: every prime `p ∣ n` satisfies it (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R1

open ArithmeticFunction

/-- Some prime factor fails the local congruence. -/
def H1 : Prop :=
  ∀ n p : ℕ, Odd n → IsSquare n → 5 ≤ n.primeFactors.card →
    p.Prime → p ∣ n → (sigma 1 (n / p ^ n.factorization p) + 1) % p ≠ 0 →
    1 + sigma 1 n = 2 * n → False

/-- Every prime factor satisfies the local congruence. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → IsSquare n → 5 ≤ n.primeFactors.card →
    (∀ p : ℕ, p.Prime → p ∣ n → (sigma 1 (n / p ^ n.factorization p) + 1) % p = 0) →
    1 + sigma 1 n = 2 * n → False

theorem main : H1 → H2 → OMA.R_OeisA215926_conjecture_1_R1_H1_R1.H2 := by
  intro h1 h2 n c0 c1 c2
  by_cases h : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (sigma 1 (n / p ^ n.factorization p) + 1) % p ≠ 0
  · obtain ⟨p, hp, hpn, hne⟩ := h
    exact h1 n p c0 c1 c2 hp hpn hne
  · push_neg at h
    exact h2 n c0 c1 c2 h

end OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R1
