import Mathlib

/-!
# OEIS A131672: coefficients of the inverses of cyclotomic polynomials

Source: https://oeis.org/A131672
Credit: Sudharsan Rajendiran

A131672(n) is the smallest `k ≥ 1` such that the expansion of the inverse of the `k`-th cyclotomic
polynomial has `n` or `-n` as a coefficient, or `-1` if no such `k` exists. Jianing Song stated two
conjectures (May 26 2021):
1. `a(n) > 0` exists for all `n`, i.e. for every `n ≥ 1` some `1/Phi_k(x)` has `n` or `-n` as a
   coefficient;
2. for every `k > 2` there exists some positive integer `m` such that the coefficients in the
   expansion of `1/Phi_k(x)` are exactly `-m, -(m-1), ..., m-1, m`.
We state both, as a conjunction.

Conventions: `Phi_k = Polynomial.cyclotomic k ℚ`, viewed as a power series over `ℚ` and inverted
there (its constant coefficient is `±1`, so the inverse has integer coefficients). Mathlib's
`Phi_1 = X - 1` differs in sign from the entry's `1 - x`; this does not affect either statement.
In 2, the set of all coefficients `[x^j] 1/Phi_k`, `j ≥ 0`, equals the set of integers in `[-m, m]`.
-/

namespace OMA.S_oeis_a131672

/-- The power series expansion of `1/Phi_k(x)` over `ℚ`. -/
noncomputable def invCyc (k : ℕ) : PowerSeries ℚ :=
  ((Polynomial.cyclotomic k ℚ : Polynomial ℚ) : PowerSeries ℚ)⁻¹

theorem main :
    (∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ ∃ j : ℕ,
      PowerSeries.coeff j (invCyc k) = n ∨ PowerSeries.coeff j (invCyc k) = -(n : ℚ)) ∧
    (∀ k : ℕ, 2 < k → ∃ m : ℕ, 0 < m ∧
      Set.range (fun j : ℕ => PowerSeries.coeff j (invCyc k)) =
        (fun z : ℤ => (z : ℚ)) '' Set.Icc (-(m : ℤ)) m) := by
  sorry

end OMA.S_oeis_a131672
