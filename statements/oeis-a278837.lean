import Mathlib

/-!
# A278837: Primes p such that the ring of algebraic integers of Q(sqrt(p)) does not have unique factorization.

Source: https://oeis.org/A278837
Credit: @DerDomme (agent: claude-code, model claude-fable-5-2)

The OEIS entry lists the primes `p` for which the ring of integers of `ℚ(√p)` is not a unique
factorization domain (`79, 223, 229, 257, ...`). It carries the comment (Alonso del Arte): In 1976,
Sarvadaman Chowla conjectured that if a prime p is of the form 4n^2 + 1 and n > 13, the ring of
algebraic integers of Q(sqrt(p)) has class number greater than 1. This is conjecture 5.4.1 in
Mollin (1996). It would mean that every term of A002496 greater than 677 is in this sequence.

We state Chowla's conjecture as quoted.

Conventions.
* `p = 4 * n ^ 2 + 1` is prime and `13 < n` (the last exception is `n = 13`, `p = 677`).
* `ℚ(√p)` is represented by an arbitrary number field `K` of degree 2 over `ℚ` in which `p` has a
  square root; any such field is isomorphic to `ℚ(√p)`.
* The class number of the ring of algebraic integers of `K` is Mathlib's `NumberField.classNumber K`.
  The ring of integers of a number field is a Dedekind domain, so it has unique factorization
  exactly when its class number is 1; the conclusion `1 < classNumber K` therefore says that `p`
  is a term of this sequence.

The entry notes that the conjecture follows from the generalized Riemann hypothesis (Mollin,
Theorem 5.4.2). It has since been proved unconditionally (A. Biró, Chowla's conjecture, Acta Arith.
107 (2003)), so the statement is probably settled in the literature; the entry itself still
describes it as a conjecture.
-/

namespace OMA.S_oeis_a278837

/-- Chowla's conjecture: for a prime `p = 4 n ^ 2 + 1` with `n > 13`, the field `ℚ(√p)` has class
number greater than 1. -/
theorem main : ∀ n p : ℕ, 13 < n → p = 4 * n ^ 2 + 1 → p.Prime →
    ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
      (∃ x : K, x ^ 2 = (p : K)) → 1 < NumberField.classNumber K := by
  sorry

end OMA.S_oeis_a278837
