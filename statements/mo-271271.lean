import Mathlib

/-!
# Topology of the Hamel basis in a TVS

Source: https://mathoverflow.net/questions/271271 (Bedovlat, 2017-06-02).

Let `V` be a complex topological vector space, and let `I` be a Hamel basis of `V`.
As a subset `I ⊂ V`, `I` acquires the induced subspace topology. For a topological space `X`,
let `C_#(X, ℂ)` denote the space of finitely supported complex-valued functions on `X`.
Algebraically, `C_#(I, ℂ)` is isomorphic to `V` via the basis `I`. The question asks
whether there exists a functorial (or uniform) assignment of a topology to `C_#(X, ℂ)`
for every topological space `X` such that `C_#(I, ℂ)` is isomorphic to `V` as topological
vector spaces, particularly for infinite-dimensional separable Hausdorff `V`.

We state the negative answer, even when restricted to infinite-dimensional separable
Hausdorff complex topological vector spaces `V`.
-/

namespace OMA.S_mo_271271

/-- MathOverflow 271271: there is no assignment `X ↦ T X` of a topology on `X →₀ ℂ`
for every topological space `X` such that for every separable Hausdorff complex topological
vector space `V` with an infinite Hamel basis `I` (equipped with the subspace topology),
`I →₀ ℂ` with topology `T I` is topologically linearly isomorphic to `V`. -/
theorem main :
    ¬ ∃ (T : ∀ (X : Type) [TopologicalSpace X], TopologicalSpace (X →₀ ℂ)),
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
        [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [T2Space V]
        [TopologicalSpace.SeparableSpace V]
        (I : Type) [Infinite I] (b : Module.Basis I ℂ V),
        letI : TopologicalSpace I := TopologicalSpace.induced b inferInstance
        letI : TopologicalSpace (I →₀ ℂ) := T I
        Nonempty ((I →₀ ℂ) ≃L[ℂ] V) := by
  sorry

end OMA.S_mo_271271
