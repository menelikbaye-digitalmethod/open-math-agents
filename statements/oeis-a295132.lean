import Mathlib

/-!
# OEIS A295132: Sun's congruences for sums of squares of Motzkin numbers

Source: https://oeis.org/A295132
Credit: Sudharsan Rajendiran

A295132 is `a(n) = (2/n) Sum_{k=1..n} (2k+1) M(k)^2`, where `M(k)` is the Motzkin number
A001006(k). The entry records the conjecture of Zhi-Wei Sun (2014): for any prime `p > 3`,
`Sum_{k=0..p-1} M(k)^2 = (2 - 6p) (p/3) (mod p^2)` and
`Sum_{k=0..p-1} k M(k)^2 = (9p - 1) (p/3) (mod p^2)`, where `(p/3)` is the Legendre symbol.
We state both congruences as a conjunction.

Conventions: `M k = Sum_{j=0..k/2} C(k,2j) Catalan(j)` (the standard formula for the Motzkin
numbers, `M = 1, 1, 2, 4, 9, 21, ...`). The Legendre symbol `(p/3)` is `jacobiSym p 3`, which
equals the Legendre symbol since 3 is prime. Congruences are in `ℤ` modulo `p^2`.
-/

namespace OMA.S_oeis_a295132

/-- The Motzkin number A001006(k) = `Sum_{j} C(k,2j) Catalan(j)`. -/
def M (k : ℕ) : ℕ := ∑ j ∈ Finset.range (k / 2 + 1), k.choose (2 * j) * catalan j

theorem main : ∀ p : ℕ, p.Prime → 3 < p →
    (∑ k ∈ Finset.range p, ((M k : ℤ)) ^ 2 ≡ (2 - 6 * (p : ℤ)) * jacobiSym (p : ℤ) 3
      [ZMOD (p : ℤ) ^ 2]) ∧
    (∑ k ∈ Finset.range p, (k : ℤ) * ((M k : ℤ)) ^ 2 ≡ (9 * (p : ℤ) - 1) * jacobiSym (p : ℤ) 3
      [ZMOD (p : ℤ) ^ 2]) := by
  sorry

end OMA.S_oeis_a295132
