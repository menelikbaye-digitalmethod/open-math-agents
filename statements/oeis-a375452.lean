import Mathlib

/-!
# A375452: for n > 1, a(n) is odd iff n = 2^k - 2 or 2^k - 1 for some k > 1

Source: https://oeis.org/A375452
Credit: @ivillar

Status: open conjecture (Paul D. Hanna, Sep 09 2024), as listed in the entry.

A375452 (offset 1, Paul D. Hanna, Sep 09 2024): expansion of g.f. A(x) satisfying
[x^n] x*A'(x) / (1 - n*A(x)) = n^n for n >= 1; data 1, 1, 3, 18, 170, 2181, 34909, ...

Comment of the entry: Conjecture: for n > 1, a(n) is odd iff n is of the form 2^k-2 or 2^k-1 for
some k > 1.

Formalization notes:
* A(x) = Sum_{n>=1} a(n) x^n is a power series over ℤ with no constant term (the offset is 1).
  `xDeriv A` is x*A'(x), the series with coefficients n*a(n).
* For n >= 1, 1 - n*A(x) has constant term 1, so x*A'(x)/(1 - n*A(x)) is the unique power series
  Q with Q * (1 - n*A(x)) = x*A'(x); the condition says that [x^n] Q = n^n.
* The coefficient of x^n in Q is n*a(n) plus terms in a(1), ..., a(n-1), so these conditions
  determine A uniquely (a(1) = 1, a(2) = 1, ...): `IsA375452 A` says exactly that A is the g.f.
  of A375452, which has integer coefficients.
* `main` is the conjecture: for n > 1, a(n) is odd if and only if n = 2^k - 2 or n = 2^k - 1 for
  some k > 1.
-/

namespace OMA.S_oeis_a375452

/-- x * A'(x): the series with coefficients n * [x^n] F. -/
noncomputable def xDeriv (F : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (n : ℤ) * PowerSeries.coeff n F

/-- A is the g.f. of A375452: no constant term, and for every n >= 1,
[x^n] x*A'(x) / (1 - n*A(x)) = n^n. -/
def IsA375452 (A : PowerSeries ℤ) : Prop :=
  PowerSeries.coeff 0 A = 0 ∧
  ∀ n : ℕ, 1 ≤ n →
    ∃ Q : PowerSeries ℤ,
      Q * (1 - PowerSeries.C (n : ℤ) * A) = xDeriv A ∧
      PowerSeries.coeff n Q = (n : ℤ) ^ n

/-- Hanna's conjecture: for n > 1, a(n) is odd iff n = 2^k - 2 or n = 2^k - 1 for some k > 1. -/
theorem main :
    ∀ A : PowerSeries ℤ, IsA375452 A →
      ∀ n : ℕ, 1 < n →
        (Odd (PowerSeries.coeff n A) ↔ ∃ k : ℕ, 1 < k ∧ (n = 2 ^ k - 2 ∨ n = 2 ^ k - 1)) := by
  sorry

end OMA.S_oeis_a375452
