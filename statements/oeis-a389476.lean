import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Algebra.GroupWithZero.Units.Basic

/-!
# A389476: a(n) is odd iff n is a term of A027383

Source: https://oeis.org/A389476
Credit: @ivillar

Status: open conjecture (Paul D. Hanna, Oct 05 2025), as listed in the entry.

A389476 (offset 1, Paul D. Hanna, Oct 05 2025): G.f. A(x) satisfies: A( x - A(x)^2/(1 - A(x))^2 ) = x; data 1, 1, 6, 47, 442,
4691, 54330, 672992, ... (A(x) = x + x^2 + 6*x^3 + ...).

Comment of the entry: Conjecture: a(n) is odd iff n is a term of A027383, where
A027383(2*m) = 3*2^m - 2 and A027383(2*m+1) = 4*2^m - 2 for m >= 0.

Formalization notes:
* A is a power series over ℤ with no constant term and a(1) = 1 (the offset is 1; the equation
  forces a(1) = 1). 1 - A(x) has constant term 1, so (1 - A(x))^2 is invertible and
  A(x)^2/(1 - A(x))^2 is `A ^ 2 * Ring.inverse ((1 - A) ^ 2)`; the inner series
  x - A(x)^2/(1 - A(x))^2 has no constant term, and the composition is `PowerSeries.subst`.
* The equation determines A uniquely (the coefficient of x^n of the composition is a(n) plus terms
  in a(1), ..., a(n-1)), so the hypotheses say exactly that A is the g.f. of A389476.
* The terms of A027383 are the numbers 3*2^m - 2 and 4*2^m - 2 (m >= 0). `main` is the
  conjecture: for every n >= 1, a(n) is odd iff n = 3*2^m - 2 or n = 4*2^m - 2 for some m >= 0.
-/

namespace OMA.S_oeis_a389476

/-- Hanna's conjecture: for n >= 1, a(n) is odd exactly when n is a term of A027383. -/
theorem main :
    ∀ A : PowerSeries ℤ,
      PowerSeries.constantCoeff A = 0 →
      PowerSeries.coeff 1 A = 1 →
      PowerSeries.subst (PowerSeries.X - A ^ 2 * Ring.inverse ((1 - A) ^ 2)) A = PowerSeries.X →
      ∀ n : ℕ, 1 ≤ n →
        (Odd (PowerSeries.coeff n A) ↔ ∃ m : ℕ, n = 3 * 2 ^ m - 2 ∨ n = 4 * 2 ^ m - 2) := by
  sorry

end OMA.S_oeis_a389476
