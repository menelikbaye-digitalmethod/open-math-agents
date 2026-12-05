import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Data.Real.Basic

/-!
# The cone where all elementary symmetric functions are nonnegative

Source: https://mathoverflow.net/questions/374371
Credit: @yhay81

The question considers the cones `Γ_{k,n} = {x ∈ ℝ^n : σ_1(x) ≥ 0, ..., σ_k(x) ≥ 0}`, where
`σ_j` is the `j`-th elementary symmetric function of the coordinates, and remarks that
`Γ_{n,n}` is obviously the nonnegative orthant.

Stated here: that remark. For `x : Fin n → ℝ`, all of `σ_1(x), ..., σ_n(x)` are nonnegative
if and only if every coordinate of `x` is nonnegative. Here `σ_j(x)` is
`Multiset.esymm (multiset of the coordinates) j`.

Not stated here: the question itself (self-duality of the cones `Γ_{k,n}`).
-/

namespace OMA.S_mo_374371

/-- `Γ_{n,n}` is the nonnegative orthant: all elementary symmetric functions of the
coordinates are nonnegative exactly when all coordinates are. -/
theorem main : ∀ (n : ℕ) (x : Fin n → ℝ),
    (∀ j : ℕ, 1 ≤ j → j ≤ n → 0 ≤ (Finset.univ.val.map x).esymm j) ↔ ∀ i, 0 ≤ x i := by
  sorry

end OMA.S_mo_374371
