import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Maximal common isotropic subspace for a finite family of skewforms

Source: https://mathoverflow.net/questions/398253 (asked in July 2021).
Credit: @yhay81

The question considers `k` alternating bilinear forms ("skewforms") `α₁, …, α_k` on an
`n`-dimensional vector space `V` over a field `F`, and asks when they must have a common
isotropic subspace of dimension `≥ 2` (a subspace `W` with `αᵢ(x, y) = 0` for all `x, y ∈ W`
and all `i`). A comment on the question gives the first step of the bound on `s_{2n}(ℚ)`:
every collection of `2n - 2` skewforms on a `2n`-dimensional space has a common `2`-dimensional
isotropic subspace, by fixing `u ≠ 0` and choosing `v` independent of `u` with `αᵢ(u, v) = 0`
for all `i`; the comment notes that this step works over any field.

Stated here: that step in its general form: over any field, if `V` has dimension `N` and
`k + 2 ≤ N`, then any `k` alternating bilinear forms on `V` have a common isotropic subspace
of dimension exactly `2`.

Not stated here: the questions on `s_{2n}(ℚ)` (which `2n` have `s_{2n}(ℚ) = 2n - 1`, and the
value of `s₆(ℚ)`), and the constructions without `2`-dimensional isotropic subspaces.
-/

namespace OMA.S_mo_398253

/-- `k ≤ N - 2` alternating bilinear forms on an `N`-dimensional space have a common
`2`-dimensional isotropic subspace. -/
theorem main :
    ∀ (F : Type) [Field F] (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      (k : ℕ) (α : Fin k → V →ₗ[F] V →ₗ[F] F),
      (∀ i x, α i x x = 0) → k + 2 ≤ Module.finrank F V →
        ∃ W : Submodule F V, Module.finrank F W = 2 ∧
          ∀ i, ∀ x ∈ W, ∀ y ∈ W, α i x y = 0 := by
  sorry

end OMA.S_mo_398253
