import Mathlib

/-!
# A primitive weird number with more than three distinct prime factors

Source: https://arxiv.org/abs/1803.00324 (Gianluca Amato, Maximilian F. Hasler, Giuseppe
Melfi and Maurizio Parton, "Primitive weird numbers having more than three distinct prime
factors"), the result named in the title and abstract.

A number is weird if it is abundant but not pseudoperfect (no set of proper divisors sums to
it), and primitive weird if moreover none of its proper divisors is weird. Before this paper
almost all known primitive weird numbers had the form 2ⁿpq. The paper's Theorem 3.1 produces
primitive weird numbers m·p₁⋯p_k with many prime factors; for instance (Remark 3.3)
m = 2¹¹, p₁ = 11321, p₂ = 12583, p₃ = 13093 gives one with four distinct prime factors.
This file states the title claim: there is a primitive weird number with more than three
distinct prime factors (using Mathlib's `Nat.Weird`). The open question mentioned in the
abstract, whether odd weird numbers exist, is not part of this statement.
-/

namespace OMA.S_arxiv_1803_00324

theorem main : ∃ w : ℕ, 3 < w.primeFactors.card ∧ w.Weird ∧
    ∀ d ∈ w.properDivisors, ¬ d.Weird := by
  sorry

end OMA.S_arxiv_1803_00324
