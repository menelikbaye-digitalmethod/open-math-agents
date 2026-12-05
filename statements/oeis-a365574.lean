import Mathlib

/-!
# OEIS A365574: g.f. A(x) with [x^(n-1)] (1 + (n+1) x A(x))^n / A(x)^n = n (n+2)^(n-2)

Source: https://oeis.org/A365574
Credit: Sudharsan Rajendiran

A365574 is the expansion of the g.f. `A(x)` satisfying
`[x^(n-1)] (1 + (n+1)*x*A(x))^n / A(x)^n = n*(n+2)^(n-2)` for `n > 1`, with `a(0) = 1` (offset 0).
The OEIS entry states two conjectures:
Conjecture 1: `a(k)` is odd iff `k = 2^n - 2` for some `n ≥ 1`.
Conjecture 2: `a(2^n - 2) ≡ 3 (mod 16)` for `n > 1`.
We state both as a conjunction.

Conventions: `A` is a formal power series over `ℚ` with constant term `1` satisfying the defining
coefficient condition for every `n > 1`. The condition for `n` determines `a(n-1)` (it enters with
coefficient `-n`), so together with `a(0) = 1` it determines `A` uniquely; the statement is phrased
for every such `A`. Since the coefficients are a priori rational, `a(k)` odd is expressed as
`∃ z : ℤ, a k = 2 * z + 1`, and the congruence as `∃ z : ℤ, a(2^n - 2) = 16 * z + 3`.
-/

namespace OMA.S_oeis_a365574

open PowerSeries

/-- The defining property of the g.f. of A365574: constant term 1 and
`[x^(n-1)] (1 + (n+1)*x*A)^n / A^n = n*(n+2)^(n-2)` for all `n > 1`. -/
def IsGF (A : PowerSeries ℚ) : Prop :=
  constantCoeff A = 1 ∧
    ∀ n : ℕ, 1 < n →
      coeff (n - 1) ((1 + ((n : PowerSeries ℚ) + 1) * X * A) ^ n * A⁻¹ ^ n) =
        (n : ℚ) * ((n : ℚ) + 2) ^ (n - 2)

/-- The two conjectures on the parity and the residues mod 16 of the coefficients of A365574. -/
theorem main : ∀ A : PowerSeries ℚ, IsGF A →
    (∀ k : ℕ, (∃ z : ℤ, coeff k A = 2 * z + 1) ↔ ∃ n : ℕ, 1 ≤ n ∧ k = 2 ^ n - 2) ∧
    (∀ n : ℕ, 1 < n → ∃ z : ℤ, coeff (2 ^ n - 2) A = 16 * z + 3) := by
  sorry

end OMA.S_oeis_a365574
