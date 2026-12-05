import Mathlib

/-!
# A holomorphic shrinking of a domain into a compact subset

Source: https://mathoverflow.net/questions/368377
Credit: @Aryan-Poonacha

If $n=1$ is this property equivalent to $X$ being a Jordan domain?
A planar Jordan domain has frontier homeomorphic to the unit circle.
The sequence converges pointwise on the open domain. The second question asks
for sufficient conditions in higher dimension and is omitted here.
The question had no accepted answer on 2026-11-29 UTC.
The answer and proof here are this submission's own.
-/

namespace OMA.S_mo_368377

theorem main :
    ¬ (∀ X : Set ℂ, IsOpen X → IsConnected X → Bornology.IsBounded X →
      ((∃ φ : ℕ → ℂ → ℂ,
          (∀ k, ContinuousOn (φ k) (closure X) ∧
            Set.MapsTo (φ k) (closure X) X ∧ DifferentiableOn ℂ (φ k) X) ∧
          ∀ z ∈ X, Filter.Tendsto (fun k => φ k z) Filter.atTop (nhds z)) ↔
        Nonempty (Circle ≃ₜ ↥(frontier X)))) := by
  sorry

end OMA.S_mo_368377
