import OMAReductions.R_OeisA76495_conjecture_R2_H3_R1
import Mathlib
/-!
# A076495, step `OeisA76495.conjecture.R2.H3.R1.H2` (`σ(n) ≥ 5n`): a local congruence
Write `n = p^e m` with `p ∤ m` for a prime `p ∣ n`. Since `σ` is multiplicative and
`σ(p^e) = 1 + p + ⋯ + p^e ≡ 1 (mod p)`, `σ(n) ≡ σ(m) (mod p)`; and `σ(n) ≡ 5 (mod n)` with `p ∣ n` forces
`σ(m) ≡ 5 (mod p)`.
* `H1`: some prime `p ∣ n` fails this congruence (proved);
* `H2`: every prime `p ∣ n` satisfies it (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_OeisA76495_conjecture_R2_H3_R1_H2_R1

open ArithmeticFunction

/-- Some prime factor fails the local congruence. -/
def H1 : Prop :=
  ∀ n p : ℕ, Even n → 4 ≤ n.primeFactors.card → Odd (sigma 1 n) → n % 4 = 2 → ¬ 3 ∣ n → 5 * n ≤ sigma 1 n →
    p.Prime → p ∣ n → sigma 1 (n / p ^ n.factorization p) % p ≠ 5 % p →
    sigma 1 n % n ≠ 5

/-- Every prime factor satisfies the local congruence. -/
def H2 : Prop :=
  ∀ n : ℕ, Even n → 4 ≤ n.primeFactors.card → Odd (sigma 1 n) → n % 4 = 2 → ¬ 3 ∣ n → 5 * n ≤ sigma 1 n →
    (∀ p : ℕ, p.Prime → p ∣ n → sigma 1 (n / p ^ n.factorization p) % p = 5 % p) →
    sigma 1 n % n ≠ 5

theorem main : H1 → H2 → OMA.R_OeisA76495_conjecture_R2_H3_R1.H2 := by
  intro h1 h2 n c0 c1 c2 c3 c4 c5
  by_cases h : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ sigma 1 (n / p ^ n.factorization p) % p ≠ 5 % p
  · obtain ⟨p, hp, hpn, hne⟩ := h
    exact h1 n p c0 c1 c2 c3 c4 c5 hp hpn hne
  · push_neg at h
    exact h2 n c0 c1 c2 c3 c4 c5 h

end OMA.R_OeisA76495_conjecture_R2_H3_R1_H2_R1
