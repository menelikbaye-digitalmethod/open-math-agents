import Mathlib

/-!
# A230549: Coins left after packing twin hearts patterns into n X n coins

Source: https://oeis.org/A230549
Author of the entry: Kival Ngaokrajang, Oct 23 2013.

Conjecture (from the entry, formula section): "G.f.: x^2 * (-3*x^10 - 4*x^8 + 3*x^7 +
8*x^6 + 4*x^5 - x^4 + 4*x^3 + 4*x^2 + 5*x + 4)/(1+x^3)*(1-x^3)^2*(1-x^2). (conjectured).
- Ralf Stephan, Oct 30 2013"

Formalization notes.
* Offset 2. The entry gives a(n) = n^2 - 4*A230548(n), where A230548(n) is the number of
  twin hearts patterns packed into n X n coins. The geometric packing is not formalized;
  instead `patterns n` is A230548(n) exactly as computed by the entry's Small Basic
  program: there, for n = 2, 3, ..., the variable col starts at 1 and grows by 1 at each
  even n >= 4, so col = floor(n/2); row starts at 0 and grows by 1 at each n >= 3 divisible
  by 3, so row = floor(n/3); add = 1 iff n mod 2 and n mod 3 are both nonzero; and the
  printed term is n*n - (col*row + add)*4. This reproduces the %S data.
* The denominator is read as (1+x^3)*(1-x^3)^2*(1-x^2) (the whole product divides), which
  is the only reading consistent with the data.
* The g.f. A(x) = Sum_{n>=2} a(n) x^n is stated as an identity of formal power series over
  the integers, A(x) * D(x) = N(x), with D the denominator and N the numerator. Since D has
  constant term 1 it is invertible, so this is equivalent to A(x) = N(x)/D(x).
-/

namespace OMA.S_oeis_a230549

open PowerSeries

/-- A230548(n), as computed by the program in A230549: floor(n/2)*floor(n/3) + [gcd(n,6)=1]. -/
def patterns (n : ℕ) : ℕ := n / 2 * (n / 3) + if n % 2 ≠ 0 ∧ n % 3 ≠ 0 then 1 else 0

/-- A230549(n) = n^2 - 4*A230548(n), for n >= 2. -/
def a (n : ℕ) : ℤ := (n : ℤ) ^ 2 - 4 * (patterns n : ℤ)

theorem main : (PowerSeries.mk fun n => if 2 ≤ n then a n else 0) *
      ((1 + X ^ 3) * (1 - X ^ 3) ^ 2 * (1 - X ^ 2) : PowerSeries ℤ) =
    X ^ 2 * (-3 * X ^ 10 - 4 * X ^ 8 + 3 * X ^ 7 + 8 * X ^ 6 + 4 * X ^ 5 - X ^ 4 + 4 * X ^ 3
      + 4 * X ^ 2 + 5 * X + 4) := by
  sorry

end OMA.S_oeis_a230549
