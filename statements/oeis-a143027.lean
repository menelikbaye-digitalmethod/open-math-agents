import Mathlib

/-!
# OEIS A143027: sturdy primes

Source: https://oeis.org/A143027
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

A prime `p` is sturdy if for every `k > 0` the binary expansion of `k p` has at least as many
`1`-bits as that of `p`. The entry records that 97685839 is not sturdy and Max Alekseyev's
conjecture that 616318177 is the next term, i.e. after the terms below 97685839 the next sturdy
prime is 616318177. `main`: 616318177 is a sturdy prime and no prime in `[97685839, 616318177)`
is sturdy.
-/

namespace OMA.S_oeis_a143027

/-- Number of `1`-bits in the binary expansion. -/
def bits (n : ℕ) : ℕ := (Nat.digits 2 n).sum

/-- `p` is a sturdy prime. -/
def Sturdy (p : ℕ) : Prop := p.Prime ∧ ∀ k : ℕ, 0 < k → bits p ≤ bits (k * p)

/-- Alekseyev's conjecture. -/
theorem main : Sturdy 616318177 ∧ ∀ p, 97685839 ≤ p → p < 616318177 → ¬ Sturdy p := by
  sorry

end OMA.S_oeis_a143027
