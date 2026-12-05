import Mathlib

/-! # Cohomology and p-adic L-functions
Source: https://mathoverflow.net/questions/430580

Test the proposed Frobenius Euler product on the smooth proper point
`Spec ℚ` over `ℚ`. At each prime `q` its good reduction is a point,
so its geometric cohomology consists of the one-dimensional degree-zero
space with identity Frobenius. Thus its reciprocal local determinant at
the negative integer `-k` is `(1 - q^k)⁻¹`. Even omitting `p`, the resulting
partial Euler products have no limit in `ℚ_[p]`. Consequently taking the
ordinary `p`-adic limit of these partial products does not give the
interpolation construction, already for the point (the zeta case).
-/

namespace OMA.S_mo_430580

open scoped BigOperators

theorem main : ∀ (p : ℕ) [Fact p.Prime], ∀ k : ℕ, 0 < k →
    ¬ ∃ L : ℚ_[p], Filter.Tendsto
      (fun N : ℕ => ∏ q ∈ Finset.range N,
        if q.Prime ∧ q ≠ p then (1 - (q : ℚ_[p]) ^ k)⁻¹ else 1)
      Filter.atTop (nhds L) := by sorry

end OMA.S_mo_430580
