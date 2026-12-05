import Mathlib

/-!
# A129756: Repetitions of odd numbers four times.

Source: https://oeis.org/A129756
Credit: @jsnider3

Formalizes the conjecture of Michel Lagneau (Apr 09 2013) recorded in A129756:
number of roots of P(x) = x^n - x^(n-1) - x^(n-2) - ... - x - 1 in the right half-plane.

Conventions:
* The sequence has offset 0 and is 1, 1, 1, 1, 3, 3, 3, 3, 5, ..., i.e. a(n) = 1 + 2*floor(n/4)
  (the entry's formula by R. J. Mathar, Jun 10 2007).
* `P n` is the complex polynomial x^n - (x^(n-1) + ... + x + 1). For n = 0 it is the constant 1,
  which has no roots while a(0) = 1, so the conjecture cannot be read with the same index n on both
  sides. Numerically (all roots computed for n = 1, ..., 40), P(n) has exactly a(n-1) roots with
  positive real part, and none on the imaginary axis; the statement therefore matches a(n) with the
  polynomial P(n+1), for every n >= 0.
* Roots are counted with multiplicity (`Polynomial.roots` is a multiset); the roots of P(n) are in
  fact simple, since (x - 1) P(n) = x^(n+1) - 2 x^n + 1. The right half-plane is `0 < z.re`.
-/

namespace OMA.S_oeis_a129756

/-- A129756 (offset 0): the odd numbers, each repeated four times. -/
def a (n : ℕ) : ℕ := 1 + 2 * (n / 4)

/-- P(n) = x^n - x^(n-1) - ... - x - 1 over the complex numbers. -/
noncomputable def P (n : ℕ) : Polynomial ℂ :=
  Polynomial.X ^ n - ∑ k ∈ Finset.range n, Polynomial.X ^ k

/-- Lagneau's conjecture recorded in A129756: a(n) is the number of roots of P(n+1) with positive
real part. -/
theorem main : ∀ n : ℕ, ((P (n + 1)).roots.filter (fun z => 0 < z.re)).card = a n := by
  sorry

end OMA.S_oeis_a129756
