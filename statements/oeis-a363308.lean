import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# A363308: a(n) is odd iff n is a power of 2 or n = 0

Source: https://oeis.org/A363308
Credit: @ivillar

Status: open conjecture (Paul D. Hanna, May 28 2023), as listed in the entry.

A363308 (offset 0, Paul D. Hanna, May 28 2023): expansion of g.f. C(x*C(x)^3), where C(x) = 1 + x*C(x)^2 is the g.f. of the
Catalan numbers (A000108); data 1, 1, 5, 26, 141, 790, 4542, ...

Comment of the entry: Conjecture: a(n) is odd iff n is a power of 2 or n = 0.

Formalization notes:
* C is a power series over ℤ with C = 1 + x*C^2. This equation determines C (its constant term is
  1, and the coefficient of x^(n+1) is a sum of products of lower coefficients), so C is the g.f.
  of the Catalan numbers.
* x*C(x)^3 has no constant term, and C(x*C(x)^3) is `PowerSeries.subst (X * C ^ 3) C`.
* The powers of 2 are 1, 2, 4, 8, ... (2^k for k >= 0). `main` is the conjecture: for every n >= 0,
  a(n) is odd if and only if n = 0 or n = 2^k for some k >= 0.
-/

namespace OMA.S_oeis_a363308

/-- Hanna's conjecture: a(n) = [x^n] C(x*C(x)^3) is odd iff n = 0 or n is a power of 2. -/
theorem main :
    ∀ C : PowerSeries ℤ, C = 1 + PowerSeries.X * C ^ 2 →
      ∀ n : ℕ, (Odd (PowerSeries.coeff n (PowerSeries.subst (PowerSeries.X * C ^ 3) C)) ↔
        n = 0 ∨ ∃ k : ℕ, n = 2 ^ k) := by
  sorry

end OMA.S_oeis_a363308
