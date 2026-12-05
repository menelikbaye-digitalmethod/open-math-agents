import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# Binary quadratic form taking values that are a rational times a square

Source: https://mathoverflow.net/questions/268719

Let `K` be a totally real number field and `a ∈ K` with `a ≠ 0` (the nondegenerate case;
if `a = 0` then `X^2 - a Y^2 = 1 * X^2` trivially satisfies the hypothesis for every totally real
number field). Assume that every `c ∈ K` represented by `q(X, Y) = X^2 - a * Y^2` that has the
same sign at every real embedding `K →+* ℝ` can be written as `r * k^2` for some `r ∈ ℚ` and
`k ∈ K`. Then `K = ℚ` (i.e., `Module.finrank ℚ K = 1`).
-/

namespace OMA.S_mo_268719

theorem main :
    ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyReal K] (a : K),
      a ≠ 0 →
      (∀ (x y : K),
        let c := x ^ 2 - a * y ^ 2
        ((∀ σ : K →+* ℝ, 0 < σ c) ∨ (∀ σ : K →+* ℝ, σ c < 0)) →
        ∃ (r : ℚ) (k : K), c = (r : K) * k ^ 2) →
      Module.finrank ℚ K = 1 := by
  sorry

end OMA.S_mo_268719
