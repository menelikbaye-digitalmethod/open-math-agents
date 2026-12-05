import Mathlib

/-!
# A225768: Least k > 0 such that k^6 + n is prime, or 0 if k^6 + n is never prime

Source: https://oeis.org/A225768
Credit: @Jakeybakeypants

`a(n)` is the least `k > 0` such that `k^6 + n` is prime, and `a(n) = 0` if
`k^6 + n` is never prime.

The OEIS entry (comment by Robert Israel) notes: if `x^6 + n` is irreducible,
the Bunyakovsky conjecture implies `a(n)` is finite, that is, some `k > 0`
makes `k^6 + n` prime (so `a(n)` is not the exceptional value 0).

This consequence is stated directly: for every natural number `n` such that
the polynomial `x^6 + n` is irreducible over the rationals, there is a
positive integer `k` with `k^6 + n` prime.
-/

namespace OMA.S_oeis_a225768

/-- If `x^6 + n` is irreducible over `ℚ`, then `k^6 + n` is prime for some
`k > 0`. -/
theorem main :
    ∀ n : ℕ, Irreducible (Polynomial.X ^ 6 + Polynomial.C (n : ℚ)) →
      ∃ k : ℕ, 0 < k ∧ (k ^ 6 + n).Prime := by
  sorry

end OMA.S_oeis_a225768
