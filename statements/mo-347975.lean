import Mathlib
/-! # Is the determinant map on moduli space of semistable vector bundles a fibration?
https://mathoverflow.net/questions/347975

Analytic formulation using the standard presentation of the Jacobian `J` by its period
uniformization `q`. Translate Pic^d by the inverse of L: `f` represents det minus L,
`E` is the moduli space with its continuous action by tensoring with Pic^0, and
`det_tensor` is the rank-r determinant-of-a-twist identity.
-/
namespace OMA.S_mo_347975

theorem main : ∀ (V J E : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [AddCommGroup J] [TopologicalSpace J] [IsTopologicalAddGroup J]
    (q : V →+ J) (hq : IsLocalHomeomorph q) (onto : Function.Surjective q)
    [TopologicalSpace E] [AddAction J E] [ContinuousVAdd J E]
    (r : ℕ) (hr : 0 < r) (f : E → J) (hf : Continuous f)
    (det_tensor : ∀ m e, f (m +ᵥ e) = r • m + f e),
    ∀ b : J, ∃ U : Set J, IsOpen U ∧ b ∈ U ∧
      ∃ t : (f ⁻¹' U) ≃ₜ (U × {e : E // f e = 0}),
        ∀ x, ((t x).1 : J) = f x := by sorry
end OMA.S_mo_347975
