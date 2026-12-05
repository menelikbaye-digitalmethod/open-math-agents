import Mathlib

/-!
# OEIS A371673: [x^(n-1)] A(x)^(n^2) = A000108(n-1) * n^n

Source: https://oeis.org/A371673
Credit: Sudharsan Rajendiran

A371673: the coefficients `a(n)` (offset 0) of the power series `A(x)` satisfying
`[x^(n-1)] A(x)^(n^2) = A000108(n-1) * n^n` for all `n ≥ 1`, where A000108 is the Catalan numbers.
The entry (Paul D. Hanna) conjectures: `a(n)` is odd for `n > 0` iff `n = 2 * A003714(k) + 1` for
some `k`, where A003714 is the Fibbinary numbers (no two adjacent `1` bits in binary).

Conventions: `A` is a formal power series over `ℚ` taken as a hypothesis with the defining
condition for all `n ≥ 1`. This determines `A` uniquely: `n = 1` gives `a(0) = 1`, and for `n ≥ 2`
the coefficient `[x^(n-1)] A^(n^2)` equals `n^2 a(n-1)` plus terms in `a(0), ..., a(n-2)`.
The coefficients are integers; `a(n)` odd is stated as `∃ z : ℤ, coeff n A = 2 z + 1`.
A Fibbinary number is `k` with `k &&& (k / 2) = 0` (no two adjacent `1` bits).
-/

namespace OMA.S_oeis_a371673

/-- The defining condition of the g.f. of A371673. -/
def IsGF (A : PowerSeries ℚ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    PowerSeries.coeff (n - 1) (A ^ (n ^ 2)) = (catalan (n - 1) : ℚ) * (n : ℚ) ^ n

/-- A003714 membership: the binary expansion of `k` has no two adjacent ones. -/
def Fibbinary (k : ℕ) : Prop := k &&& (k / 2) = 0

theorem main :
    ∀ A : PowerSeries ℚ, IsGF A → ∀ n : ℕ, 0 < n →
      ((∃ z : ℤ, PowerSeries.coeff n A = 2 * (z : ℚ) + 1) ↔ ∃ k, Fibbinary k ∧ n = 2 * k + 1) := by
  sorry

end OMA.S_oeis_a371673
