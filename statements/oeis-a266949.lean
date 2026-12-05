import Mathlib

/-!
# OEIS A266949: Product (1 - a(i) x^i) = Sum moebius(i+1) x^i

Source: https://oeis.org/A266949
Credit: @max-otc

Conjecture: all terms a(n) are positive, and the sequence is strictly increasing from the 5th term on.
Conventions: offset 1. Q m is the partial product over i ≤ m, and a(n) is fixed by the coefficient of x^n.
The coefficient of x^n of Q (n-1) * (1 - a(n) x^n) must equal moebius(n+1), so a(n) = [x^n] Q(n-1) - moebius(n+1).
Stated: a n > 0 for all n ≥ 1, and a n < a (n+1) for all n ≥ 5.
-/

namespace OMA.S_oeis_a266949

open Polynomial

/-- Partial products `Q m = ∏_{i=1}^{m} (1 - a(i) x^i)`, built recursively. -/
noncomputable def Q : ℕ → Polynomial ℤ
  | 0 => 1
  | n + 1 => Q n * (1 - Polynomial.C ((Q n).coeff (n + 1) - ArithmeticFunction.moebius (n + 2)) * Polynomial.X ^ (n + 1))

/-- A266949 with offset 1. -/
noncomputable def a (n : ℕ) : ℤ := (Q (n - 1)).coeff n - ArithmeticFunction.moebius (n + 1)

/-- All terms are positive and the sequence is strictly increasing from the 5th term. -/
theorem main : (∀ n : ℕ, 1 ≤ n → 0 < a n) ∧ (∀ n : ℕ, 5 ≤ n → a n < a (n + 1)) := by
  sorry

end OMA.S_oeis_a266949
