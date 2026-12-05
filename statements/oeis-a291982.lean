import Mathlib

/-!
# A291982: a(n) = Euler(n, n+1) * 2^valuation(n+1, 2), where Euler(n, x) denotes the Euler
polynomial.

Source: https://oeis.org/A291982
Credit: @Squee451

Data (offset 0): 1, 3, 6, 161, 380, 9251, 68922, 9718545, 24721272, 1140755269, 14712346550, ...

Conjecture (in the entry's comments; the entry is by Peter Luschny, Sep 22 2017): If n >= 2 is even
then n*(n+1) divides a(n).
(In the data: a(2) = 6 = 2*3, a(4) = 380 = 4*5*19, a(6) = 68922 = 6*7*1641.)

Conventions.
* Mathlib has no Euler polynomials, so the value `E_n(x)` is defined by the standard recurrence
  `E_n(x) = x^n - (1/2) * ∑_{k<n} binomial(n,k) * E_k(x)`, which is the identity
  `E_n(x+1) + E_n(x) = 2*x^n` combined with `E_n(x+1) = ∑_{k≤n} binomial(n,k) * E_k(x)`. It gives
  `E_0 = 1`, `E_1 = x - 1/2`, `E_2 = x^2 - x`, `E_3 = x^3 - (3/2)*x^2 + 1/4`.
* `valuation(n+1, 2)` is the exponent of 2 in `n + 1`, `padicValNat 2 (n + 1)`.
* The terms are computed in ℚ; "n*(n+1) divides a(n)" is stated as `a n = n * (n+1) * z` for an
  integer `z`, which also says that `a n` is an integer.
-/

namespace OMA.S_oeis_a291982

/-- The value at `x` of the Euler polynomial `E_n`. -/
def euler (n : ℕ) (x : ℚ) : ℚ :=
  x ^ n - (1 / 2) * ∑ k : Fin n, (n.choose k : ℚ) * euler k x
termination_by n
decreasing_by all_goals omega

/-- The sequence: `a(n) = E_n(n+1) * 2^valuation(n+1, 2)`. -/
def a (n : ℕ) : ℚ := euler n ((n : ℚ) + 1) * 2 ^ padicValNat 2 (n + 1)

theorem main : ∀ n : ℕ, 2 ≤ n → Even n →
    ∃ z : ℤ, a n = (n : ℚ) * ((n : ℚ) + 1) * (z : ℚ) := by
  sorry

end OMA.S_oeis_a291982
