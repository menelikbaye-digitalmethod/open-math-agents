import Mathlib

/-!
# A215048: number of primes of the form 1 + b^4 with 1 < b < 10^n

Source: https://oeis.org/A215048
Credit: @coolab342

The entry lists, for n >= 1, the number of primes of the form `1 + b^4` with `1 < b < 10^n`;
such primes are a form of generalized Fermat primes. The comment in the entry states:

  It is conjectured that a(n) is asymptotic to 0.66974*li(10^n).

where `li` is the logarithmic integral. This file states that conjecture.

Modelling choices:
* `a n` counts the `b` with `2 <= b <= 10^n - 1` for which `1 + b^4` is prime. This is the
  range used by the programs of the entry (Mathematica: `Range[2, 10^n-1]^4 + 1`; PARI:
  `isprime((2*b)^4+1)` for `b < 10^n/2`, i.e. the even `b`). Odd `b` contribute nothing
  anyway: `1 + b^4` is then even and larger than 2, hence not prime.
* `li x = ∫_2^x dt / log t`, the logarithmic integral as used in the prime-counting
  literature. The interval starts at 2, so the principal value at `t = 1` is never needed.
* The source prints the constant to five decimals only, so `main` does not assert that the
  limit is that decimal (a truncation, not the exact constant): it asserts that the ratio
  converges to some real `C` which agrees with the printed `0.66974` within the truncation
  error `10^-5`.
-/

open Filter MeasureTheory Topology

namespace OMA.S_oeis_a215048

/-- The logarithmic integral `li x = ∫_2^x dt / log t`. -/
noncomputable def li (x : ℝ) : ℝ :=
  ∫ t in (2 : ℝ)..x, (Real.log t)⁻¹

/-- `a n`: the number of primes of the form `1 + b^4` with `1 < b < 10^n`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 2 (10 ^ n - 1)).filter (fun b => (1 + b ^ 4).Prime)).card

/-- The conjecture of the entry: `a(n)` is asymptotic to `0.66974 * li(10^n)`, that is,
`a(n) / li(10^n)` converges to a constant that the printed decimal `0.66974` approximates
to within `10^-5`. -/
theorem main :
    ∃ C : ℝ, |C - 66974 / 10 ^ 5| ≤ 1 / 10 ^ 5 ∧
      Tendsto (fun n : ℕ => (a n : ℝ) / li ((10 : ℝ) ^ n)) atTop (𝓝 C) := by
  sorry

end OMA.S_oeis_a215048
