import Mathlib

/-!
# OEIS A375281: distinct omega, primorial kernel of adjacent products

Source: https://oeis.org/A375281
Credit: Sudharsan Rajendiran

A375281 is the lexicographically earliest infinite sequence of distinct positive integers such
that for all `n > 1`, `a(n-1)` and `a(n)` do not have the same number of distinct prime divisors,
whereas the squarefree kernel of their product is a primorial number (a term of A002110). It is
conjectured (David James Sycamore, Michael De Vlieger, 2024) to be a permutation of the positive
integers, with the primes in order. We state both, for every sequence satisfying the definition.

Conventions: we index from 0, `f i = a(i + 1)`. A sequence is valid if its terms are positive and
distinct, and every adjacent pair `x = f i`, `y = f (i+1)` has `omega(x) ≠ omega(y)` and
`rad(x y) = primorial k` for some `k` (Mathlib `primorial k` is the product of the primes `≤ k`,
so these values are exactly the terms of A002110). The lexicographically earliest infinite valid
sequence is characterized by: it is valid, and each term is the least value that some valid
sequence takes at that position while agreeing with it at all earlier positions.
-/

namespace OMA.S_oeis_a375281

/-- The squarefree kernel `rad(m)`. -/
def rad (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

/-- The adjacency condition on consecutive terms. -/
def Adj (x y : ℕ) : Prop :=
  x.primeFactors.card ≠ y.primeFactors.card ∧ ∃ k : ℕ, rad (x * y) = primorial k

/-- A valid infinite sequence (0-indexed). -/
def Valid (f : ℕ → ℕ) : Prop :=
  (∀ i, 0 < f i) ∧ Function.Injective f ∧ ∀ i, Adj (f i) (f (i + 1))

/-- `a` is the lexicographically earliest valid infinite sequence. -/
def IsLexEarliest (a : ℕ → ℕ) : Prop :=
  Valid a ∧ ∀ n, a n = sInf {v | ∃ f, Valid f ∧ (∀ i < n, f i = a i) ∧ f n = v}

theorem main :
    ∀ a : ℕ → ℕ, IsLexEarliest a →
      (∀ m : ℕ, 1 ≤ m → ∃ i, a i = m) ∧
        ∀ i j : ℕ, (a i).Prime → (a j).Prime → a i < a j → i < j := by
  sorry

end OMA.S_oeis_a375281
