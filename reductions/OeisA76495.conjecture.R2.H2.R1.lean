import OMAReductions.R_OeisA76495_conjecture_R2
import Mathlib
/-!
# A076495, step `OeisA76495.conjecture.R2.H2` (odd non-square with at least eight prime factors): a congruence obstruction
If `σ(n) ≡ 5 (mod n)` then `σ(n) ≡ 5 (mod p)` for every prime `p ∣ n`. Writing `n = p^e m` with
`p ∤ m`, `σ(n) = σ(p^e) σ(m)` and `σ(p^e) = 1 + p + ⋯ + p^e ≡ 1 (mod p)`, so `σ(m) ≡ 5 (mod p)`.
* `H1`: some prime `p ∣ n` has `σ(n / p^{v_p(n)}) ≢ 5 (mod p)`;
* `H2`: every prime `p ∣ n` has `σ(n / p^{v_p(n)}) ≡ 5 (mod p)` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_OeisA76495_conjecture_R2_H2_R1

open ArithmeticFunction

/-- Some prime factor fails the local congruence. -/
def H1 : Prop :=
  ∀ n p : ℕ, Odd n → 8 ≤ n.primeFactors.card → ¬ IsSquare n →
    p.Prime → p ∣ n → sigma 1 (n / p ^ n.factorization p) % p ≠ 5 % p →
    sigma 1 n % n ≠ 5

/-- Every prime factor satisfies the local congruence. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 8 ≤ n.primeFactors.card → ¬ IsSquare n →
    (∀ p : ℕ, p.Prime → p ∣ n → sigma 1 (n / p ^ n.factorization p) % p = 5 % p) →
    sigma 1 n % n ≠ 5

theorem main : H1 → H2 → OMA.R_OeisA76495_conjecture_R2.H2 := by
  intro h1 h2 n c1 c2 c3
  by_cases h : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ sigma 1 (n / p ^ n.factorization p) % p ≠ 5 % p
  · obtain ⟨p, hp, hpn, hne⟩ := h
    exact h1 n p c1 c2 c3 hp hpn hne
  · push_neg at h
    exact h2 n c1 c2 c3 h

end OMA.R_OeisA76495_conjecture_R2_H2_R1
