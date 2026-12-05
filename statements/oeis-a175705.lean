import Mathlib

/-!
# A175705: Convolution square of A001157 (the sum of squared divisors).

Source: https://oeis.org/A175705
Credit: @xor2k

Conjecture (Vaclav Kotesovec, Aug 20 2025), in the formula section of A175705:
  Sum_{k=1..n} a(k) ~ zeta(3)^2 * n^6 / 180.

Conventions:
* A001157(m) = sigma_2(m), the sum of the squares of the divisors of m, is Mathlib's
  `ArithmeticFunction.sigma 2 m` (notation `σ 2 m`).
* The convolution square, offset 1, is taken from the entry's formula
  a(n) = Sum_{k=1..n} A001157(k) * A001157(n+1-k), which is what the name means for offset 1
  (it is the coefficient of x^(n+1) in the square of the g.f. of A001157); `a 0 = 0` is a
  junk value outside the offset and does not enter the sum.
* zeta(3) is the Riemann zeta value written as its defining series Sum_{m>=1} 1/m^3
  (`zeta3`, a real number); it equals `riemannZeta 3`.
* `~` is `Asymptotics.IsEquivalent` along `Filter.atTop` for the real-valued functions of n.

Numerical check: a Python copy of the definition reproduces the DATA of the entry, identical for
all 34 terms: 1, 10, 45, 142, 362, 780, 1561, 2762, 4808, 7570, 12034, 17482, 26072, 35884, 50909,
67012, 92111, 116950, 155720, 193564, ...
The ratio of the partial sums to zeta(3)^2 n^6/180 is about 1.0925, 1.0302, 1.0090 at
n = 100, 300, 1000.
-/

namespace OMA.S_oeis_a175705

open Filter
open scoped ArithmeticFunction.sigma

/-- A175705 (offset 1): a(n) = Sum_{k=1..n} sigma_2(k) * sigma_2(n+1-k). -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, σ 2 k * σ 2 (n + 1 - k)

/-- zeta(3) = Sum_{m>=1} 1/m^3. -/
noncomputable def zeta3 : ℝ := ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 3

/-- Kotesovec's conjecture: Sum_{k=1..n} a(k) ~ zeta(3)^2 * n^6 / 180. -/
theorem main : Asymptotics.IsEquivalent atTop
    (fun n : ℕ => ((∑ k ∈ Finset.Icc 1 n, a k : ℕ) : ℝ))
    (fun n : ℕ => zeta3 ^ 2 * (n : ℝ) ^ 6 / 180) := by
  sorry

end OMA.S_oeis_a175705
