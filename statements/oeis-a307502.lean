import Mathlib

/-!
# A307502: Self-convolution of the Dedekind psi function (A001615).

Source: https://oeis.org/A307502
Credit: @xor2k

Conjecture (Vaclav Kotesovec, Aug 20 2025), in the formula section of A307502:
  Sum_{k=1..n} a(k) ~ 75 * n^4 / (8 * Pi^4).

Conventions:
* A001615(m) = psi(m) is the Dedekind psi function, defined by its name
  m * Product_{p | m, p prime} (1 + 1/p); it is written over the rationals (`psi`), and takes
  the integer values of A001615 for m >= 1.
* The self-convolution, offset 1, is taken from the entry's formula
  a(n) = Sum_{k=1..n-1} A001615(k) * A001615(n-k), so a(1) = 0 (an empty sum, as in the DATA);
  `a 0 = 0` is a junk value outside the offset and does not enter the sum.
* Pi is `Real.pi`; `~` is `Asymptotics.IsEquivalent` along `Filter.atTop` for the real-valued
  functions of n.

Numerical check: a Python copy of the definitions reproduces the DATA of the entry, identical for
all 46 terms: 0, 1, 6, 17, 36, 64, 108, 172, 240, 340, 444, 612, 744, 980, 1164, 1504, 1704,
2172, 2388, 2964, ...
The ratio of the prefix sums to 75 n^4/(8 Pi^4) is about 1.0046, 1.00048, 1.00009 at
n = 100, 1000, 5000.
-/

namespace OMA.S_oeis_a307502

open Filter

/-- A001615: the Dedekind psi function psi(m) = m * Product_{p | m} (1 + 1/p). -/
def psi (m : ℕ) : ℚ := (m : ℚ) * ∏ p ∈ m.primeFactors, (1 + 1 / (p : ℚ))

/-- A307502 (offset 1): a(n) = Sum_{k=1..n-1} psi(k) * psi(n-k). -/
def a (n : ℕ) : ℚ := ∑ k ∈ Finset.Icc 1 (n - 1), psi k * psi (n - k)

/-- Kotesovec's conjecture: Sum_{k=1..n} a(k) ~ 75 * n^4 / (8 * Pi^4). -/
theorem main : Asymptotics.IsEquivalent atTop
    (fun n : ℕ => ((∑ k ∈ Finset.Icc 1 n, a k : ℚ) : ℝ))
    (fun n : ℕ => 75 * (n : ℝ) ^ 4 / (8 * Real.pi ^ 4)) := by
  sorry

end OMA.S_oeis_a307502
