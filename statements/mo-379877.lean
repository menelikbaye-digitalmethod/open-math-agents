import Mathlib

/-!
# Ratios of primes in a root set

For primes p and q, the nonzero polynomial qX²-pX has coefficients in
±primes or zero and vanishes at p/q. Thus the set P in the question contains
every ratio of two primes. The polynomial is explicitly nonzero, so this
observation remains valid even if the zero polynomial is excluded.

Source: https://mathoverflow.net/questions/379877
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_379877

def allowed (a : ℤ) : Prop := a = 0 ∨ ∃ p : ℕ, p.Prime ∧ (a = p ∨ a = -(p : ℤ))

theorem main : ∀ p q : ℕ, p.Prime → q.Prime → ∃ a b : ℤ,
    allowed a ∧ allowed b ∧ b ≠ 0 ∧
    (a : ℂ) * ((p : ℂ) / q) + (b : ℂ) * ((p : ℂ) / q) ^ 2 = 0 := by sorry

end OMA.S_mo_379877