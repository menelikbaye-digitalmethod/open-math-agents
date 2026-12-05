import Mathlib
/-! # The closure of a point in a moduli stack
https://mathoverflow.net/questions/451775

We work with the underlying space and the continuous open surjection from a smooth scheme atlas. The fibre of its classifying map is the locus of fibres representing the specified moduli point (up to common field extension).
-/
namespace OMA.S_mo_451775
open AlgebraicGeometry
universe u

theorem main : ∀ (X : Type u) [TopologicalSpace X] (U : Scheme.{u}) (a : U → X),
    Continuous a → IsOpenMap a → Function.Surjective a → ∀ P Q : X,
    (Q ∈ closure ({P} : Set X) ↔ ∀ u : U, a u = Q →
      u ∈ closure (a ⁻¹' ({P} : Set X))) ∧
    (∀ (S : Scheme.{u}) (f : S → X), Continuous f → ∀ η s : S,
      IsGenericPoint η Set.univ → f η = Q → f s = P → P ∈ closure ({Q} : Set X)) := by sorry
end OMA.S_mo_451775
