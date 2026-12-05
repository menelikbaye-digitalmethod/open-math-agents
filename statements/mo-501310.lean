import Mathlib
/-! # Is there an algebraic notion of two primes being close?
https://mathoverflow.net/questions/501310

Use the ℓ-adic norm of the difference, restricted to prime numbers. -/
namespace OMA.S_mo_501310
abbrev Pr := {p : ℕ // Nat.Prime p}
def d (ℓ : ℕ) (p q : Pr) : ℚ := padicNorm ℓ ((p.val : ℚ) - q.val)
theorem main : ∀ ℓ : ℕ, Nat.Prime ℓ →
  (∀ p q, 0 ≤ d ℓ p q) ∧ (∀ p q, d ℓ p q = 0 ↔ p = q) ∧
  (∀ p q, d ℓ p q = d ℓ q p) ∧
  (∀ p q r, d ℓ p r ≤ max (d ℓ p q) (d ℓ q r)) := by sorry
end OMA.S_mo_501310
