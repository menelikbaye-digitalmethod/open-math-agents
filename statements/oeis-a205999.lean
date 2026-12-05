import Mathlib

/-!
# OEIS A205999: Inverse Euler transform of A195980

Source: https://oeis.org/A205999
Credit: Sudharsan Rajendiran

A195980 lists the coefficients of the leading root `A(x) = 1 + x + 2x^2 + 4x^3 + 9x^4 + ...` of the
partial theta function `Sum_{n>=0} x^n y^(n(n-1)/2)`, i.e. the formal power series with
`Sum_{n>=0} (-1)^n x^(n(n-1)/2) A(x)^n = 0`. A205999 (offset 0) is its inverse Euler transform:
`A(x) = Prod_{k>=1} (1 - x^k)^(-a(k-1))`, so `a(0), a(1), a(2), ... = 1, 1, 2, 4, 10, 23, 61, ...`.
The entry (N. J. A. Sloane) states the conjecture that the sequence is positive, nondecreasing and
strictly convex. We state: `0 < a(n)`, `a(n) ≤ a(n+1)` and `a(n+1) - a(n) < a(n+2) - a(n+1)` for
all `n ≥ 0`.

Conventions: `A` and `a` are taken as hypotheses over `ℚ`.
* `IsLeadingRoot A`: for every `m`, the coefficient of `x^m` in
  `Sum_{n>=0} (-1)^n x^(n(n-1)/2) A^n` vanishes; only the terms with `n(n-1)/2 ≤ m` contribute,
  and all of them have `n ≤ m + 1`, so this is a finite sum. This determines `A` uniquely: the
  `n = 0, 1` terms give `[m = 0] - [x^m] A`, and the terms with `n ≥ 2` involve only coefficients
  of `A` of index `< m`.
* `IsInvEuler A a`: the product identity `A = Prod_{k>=1} (1 - x^k)^(-a(k-1))` is expressed by its
  equivalent logarithmic-derivative form (valid over `ℚ` for series with constant term 1):
  `constantCoeff A = 1` and `x A'(x) = A(x) * Sum_{n>=1} (Sum_{d | n} d a(d-1)) x^n`, which
  determines `a(n-1)` from the coefficient of `x^n`.
Numerically checked against the listed terms of A195980 and A205999.
-/

namespace OMA.S_oeis_a205999

/-- `A` is the leading root of the partial theta function: the coefficient of `x^m` in
`Sum_{n>=0} (-1)^n x^(n(n-1)/2) A^n` vanishes for every `m`. -/
def IsLeadingRoot (A : PowerSeries ℚ) : Prop :=
  ∀ m : ℕ, ∑ n ∈ Finset.range (m + 2),
    (if n * (n - 1) / 2 ≤ m then
      (-1 : ℚ) ^ n * PowerSeries.coeff (m - n * (n - 1) / 2) (A ^ n) else 0) = 0

/-- `a` (offset 0) is the inverse Euler transform of the coefficients of `A`, that is
`A = Prod_{k>=1} (1 - x^k)^(-a(k-1))`, in logarithmic-derivative form. -/
def IsInvEuler (A : PowerSeries ℚ) (a : ℕ → ℚ) : Prop :=
  PowerSeries.constantCoeff A = 1 ∧
    PowerSeries.X * PowerSeries.derivative ℚ A =
      A * PowerSeries.mk (fun n => ∑ d ∈ n.divisors, (d : ℚ) * a (d - 1))

theorem main : ∀ (A : PowerSeries ℚ) (a : ℕ → ℚ), IsLeadingRoot A → IsInvEuler A a →
    (∀ n : ℕ, 0 < a n) ∧ (∀ n : ℕ, a n ≤ a (n + 1)) ∧
      (∀ n : ℕ, a (n + 1) - a n < a (n + 2) - a (n + 1)) := by
  sorry

end OMA.S_oeis_a205999
