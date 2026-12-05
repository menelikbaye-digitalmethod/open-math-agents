import Mathlib

/-!
# OEIS A305030: primitive roots that are sums of two central binomial coefficients

Source: https://oeis.org/A305030 (OEIS Foundation, CC BY-SA 4.0).

Entry: Number of pairs {k, m} with 0 <= k <= m such that
binomial(2k,k) + binomial(2m,m) is not only a primitive root modulo prime(n)
but also smaller than prime(n).

Conjecture 1 (Zhi-Wei Sun): a(n) > 0 for all n > 1. In other words, any odd
prime p has a primitive root g < p which is the sum of two central binomial
coefficients.
Conjecture 2: Each odd prime p has a primitive root g < p which is the sum of
two Catalan numbers.

Formalization notes:
* Both conjectures of the entry are stated, as a conjunction, in their
  "any odd prime p" forms.
* Central binomial coefficients are binomial(2k, k) (`Nat.centralBinom k`,
  k ≥ 0); Catalan numbers are `catalan k` (k ≥ 0).
* "Primitive root modulo p" is `IsPrimitiveRoot g (p - 1)` in `ZMod p`.
-/

namespace OMA.S_oeis_a305030

/-- Sun's Conjectures 1 and 2 in A305030. -/
theorem main :
    (∀ p : ℕ, p.Prime → p ≠ 2 → ∃ k m : ℕ,
      Nat.centralBinom k + Nat.centralBinom m < p ∧
      IsPrimitiveRoot ((Nat.centralBinom k + Nat.centralBinom m : ℕ) : ZMod p) (p - 1)) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → ∃ k m : ℕ,
      catalan k + catalan m < p ∧
      IsPrimitiveRoot ((catalan k + catalan m : ℕ) : ZMod p) (p - 1)) := by
  sorry

end OMA.S_oeis_a305030
