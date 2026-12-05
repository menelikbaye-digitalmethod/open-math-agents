import Mathlib

/-!
# OEIS A365026: supercongruences for (5n)! (9n/2)! (n/2)! / ((2n)!^2 (5n/2)!^2 n!)

Source: https://oeis.org/A365026
Credit: Sudharsan Rajendiran

A365026(n) = (5n)! (9n/2)! (n/2)! / ((2n)!^2 (5n/2)!^2 n!), offset 0, where fractional factorials are
defined via the gamma function, `(x)! = Gamma(1 + x)`. The terms are integers (the first are 1, 126, 79380, 65523780). Peter Bala
(author of the entry, Aug 17 2023) conjectured the supercongruences `a(n p^r) ≡ a(n p^(r-1)) (mod p^(3r))` for all primes `p ≥ 5`
and all integers `n ≥ 0`, `r ≥ 1`.

Conventions: `a n` is the real number given by the formula, integer factorials as `Nat.factorial` and the
half-integer ones as `Real.Gamma (k / 2 + 1)`. Since the terms are integers, the congruence is stated as:
the difference `a (n * p ^ r) - a (n * p ^ (r - 1))` equals `p ^ (3 r)` times an integer.
-/

namespace OMA.S_oeis_a365026

/-- A365026(n) = (5n)! (9n/2)! (n/2)! / ((2n)!^2 (5n/2)!^2 n!), with `(x)! = Gamma(1 + x)`. -/
noncomputable def a (n : ℕ) : ℝ :=
  ((5 * n).factorial : ℝ) * Real.Gamma (((9 * n : ℕ) : ℝ) / 2 + 1) * Real.Gamma ((n : ℝ) / 2 + 1) /
    (((2 * n).factorial : ℝ) ^ 2 * Real.Gamma (((5 * n : ℕ) : ℝ) / 2 + 1) ^ 2 * (n.factorial : ℝ))

theorem main : ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n r : ℕ, 1 ≤ r →
    ∃ z : ℤ, a (n * p ^ r) - a (n * p ^ (r - 1)) = (p : ℝ) ^ (3 * r) * z := by
  sorry

end OMA.S_oeis_a365026
