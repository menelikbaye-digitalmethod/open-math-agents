import Mathlib

/-!
# A379757: Prime addition and perfect-power reduction

Source: https://oeis.org/A379757
-- Credit: @julianibarz

Statement:
Conjecture: log(a(n)) ~ k*sqrt(n).

Conventions:
- The offset is 1: a(1) = 0, a(2) = 1, a(3) = 2. The value at 0 is unused.
- For n >= 4, a prime previous term gives the sum of the two previous terms;
  a perfect power gives the previous term divided by its root; otherwise add 1.
- As in the source Mathematica program, the power exponent is the gcd of the
  prime-factor exponents. Its root is the product with those exponents divided
  by that gcd. Thus the maximal exponent resolves nonunique power expressions.
- The constant k is existentially quantified over the reals. The symbol ~ means
  that the quotient tends to 1 as the natural-number index tends to infinity.
- Logarithm and square root are real. Lean makes log(0) total; the finite initial
  indices with a(n) = 0 or a(n) = 1 do not affect the limit at infinity.
-/

namespace OMA.S_oeis_a379757

/-- The largest exponent in a perfect-power representation of m > 1. -/
def powerExponent (m : ℕ) : ℕ :=
  m.primeFactors.gcd (fun p ↦ m.primeFactorsList.count p)

/-- The root for the maximal exponent, as in the source Mathematica program. -/
def powerRoot (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors, p ^ (m.primeFactorsList.count p / powerExponent m)

/-- The prime branch takes precedence over the perfect-power branch. -/
def step (previous current : ℕ) : ℕ :=
  if current.Prime then previous + current
  else if 1 < powerExponent current then current / powerRoot current
  else current + 1

/-- OEIS indexing starts at 1; the unused index 0 is filled with 0. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | n + 4 => step (a (n + 2)) (a (n + 3))

theorem main :
    ∃ k : ℝ, Filter.Tendsto
      (fun n : ℕ ↦ Real.log (a n : ℝ) / (k * Real.sqrt (n : ℝ)))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a379757
