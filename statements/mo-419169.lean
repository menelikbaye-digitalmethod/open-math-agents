import Mathlib

/-!
# Inequality of product of discrete cosines

Source: https://mathoverflow.net/questions/419169
Credit: @JeremyDevs

Question (MathOverflow 419169, 2022). Let `k, a, b, c` be odd positive integers. Consider the
inequality
`∑_{x,y ∈ [k]} cos^a(2πx/k) · cos^b(2πy/k) · cos^c(2π(x+y)/k) ≥ 1`, where
`[k] = {0, 1, ..., k-1}`. The asker proved this inequality with combinatorial methods (it comes
from Sidorenko's conjecture) and asks for an analytic or representation-theoretic proof.

`main` states the inequality.

Conventions:
* `x, y` range over `Finset.range k`; the cosines are real and the exponents are natural numbers.
-/

namespace OMA.S_mo_419169

/-- For odd positive integers `k, a, b, c`,
`∑_{x,y<k} cos^a(2πx/k) cos^b(2πy/k) cos^c(2π(x+y)/k) ≥ 1`. -/
theorem main : ∀ k a b c : ℕ, Odd k → Odd a → Odd b → Odd c →
    1 ≤ ∑ x ∈ Finset.range k, ∑ y ∈ Finset.range k,
      Real.cos (2 * Real.pi / k * x) ^ a * Real.cos (2 * Real.pi / k * y) ^ b *
        Real.cos (2 * Real.pi / k * (x + y)) ^ c := by
  sorry

end OMA.S_mo_419169
