import Mathlib

/-!
# A329067: constant term of a power of a two-variable Laurent polynomial (closed taxicab-5 walks)

Source: https://oeis.org/A329067
-- Credit: @julianibarz

Statement:
a(n) is the constant term in the expansion of
((x^5 + x^3 + x + 1/x + 1/x^3 + 1/x^5)*(y^5 + y^3 + y + 1/y + 1/y^3 + 1/y^5)
 - (x^3 + x + 1/x + 1/x^3)*(y^3 + y + 1/y + 1/y^3))^(2*n).
Conjecture (Vaclav Kotesovec, Nov 04 2019): a(n) ~ 400^n / (17*Pi*n).

Conventions:
- Offset 0 (a(0) = 1, a(1) = 20, a(2) = 2100, ...).
- Expanding the Laurent polynomial P gives the sum of x^u*y^v over the 20 exponent
  pairs (u, v) with u, v in {-5,-3,-1,1,3,5} but not both in {-3,-1,1,3}; every
  coefficient is 1. This set is `steps` below.
- `walks k p` is the coefficient of x^p.1*y^p.2 in P^k, defined by the recursion
  P^(k+1) = P^k * P; equivalently the number of k-step walks from the origin to p
  using `steps`. So a(n) = walks (2n) (0,0). (The OEIS comment counts closed walks
  with steps |t_1| + |t_2| = 5; the change of variables u = t_1 + t_2, v = t_1 - t_2
  maps those 20 steps bijectively onto `steps`, so the counts agree.)
- The asymptotic ~ is read as Asymptotics.IsEquivalent along Filter.atTop on ℕ,
  with the right-hand side 400^n / (17 * π * n) as a real number.
-/

namespace OMA.S_oeis_a329067

/-- Odd integers of absolute value at most 5. -/
def oddUpTo5 : Finset ℤ := {-5, -3, -1, 1, 3, 5}

/-- Odd integers of absolute value at most 3. -/
def oddUpTo3 : Finset ℤ := {-3, -1, 1, 3}

/-- Exponent pairs of the monomials of the Laurent polynomial (each with coefficient 1). -/
def steps : Finset (ℤ × ℤ) := (oddUpTo5 ×ˢ oddUpTo5) \ (oddUpTo3 ×ˢ oddUpTo3)

/-- Coefficient of x^p.1 * y^p.2 in P^k (number of k-step walks from 0 to p). -/
def walks : ℕ → ℤ × ℤ → ℕ
  | 0, p => if p = 0 then 1 else 0
  | k + 1, p => ∑ s ∈ steps, walks k (p - s)

/-- A329067: the constant term of P^(2n). -/
def a (n : ℕ) : ℕ := walks (2 * n) 0

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (400 : ℝ) ^ n / (17 * Real.pi * n)) := by
  sorry

end OMA.S_oeis_a329067
