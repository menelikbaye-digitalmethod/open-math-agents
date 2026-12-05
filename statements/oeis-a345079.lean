import Mathlib

/-!
# OEIS A345079: spread of the coefficients of the n-th cyclotomic polynomial

Source: https://oeis.org/A345079
Credit: Sudharsan Rajendiran

A345079: consider the coefficients in the expansion of the `n`-th cyclotomic polynomial; `a(n)` is
the difference between the extremes (largest minus smallest coefficient), offset 1. The entry
(Jianing Song and Robert G. Wilson v, Jun 2021) conjectures that every number occurs in this
sequence; since the values are nonnegative, we state that every nonnegative integer `k` equals
`a(n)` for some `n >= 1` (the entry lists first occurrences for all `k >= 0`).

Conventions: the coefficients are those of `x^0, ..., x^d` with `d` the degree of
`Polynomial.cyclotomic n ℤ`, including zero coefficients (so `a(4) = 1` for `x^2 + 1`, matching the
data). The extremes are `Finset.sup'` and `Finset.inf'` over `Finset.range (d + 1)`.
-/

namespace OMA.S_oeis_a345079

/-- A345079(n): largest minus smallest coefficient of the `n`-th cyclotomic polynomial. -/
noncomputable def a (n : ℕ) : ℤ :=
  (Finset.range ((Polynomial.cyclotomic n ℤ).natDegree + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      (fun k => (Polynomial.cyclotomic n ℤ).coeff k) -
    (Finset.range ((Polynomial.cyclotomic n ℤ).natDegree + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      (fun k => (Polynomial.cyclotomic n ℤ).coeff k)

theorem main : ∀ k : ℕ, ∃ n : ℕ, 1 ≤ n ∧ a n = (k : ℤ) := by
  sorry

end OMA.S_oeis_a345079
