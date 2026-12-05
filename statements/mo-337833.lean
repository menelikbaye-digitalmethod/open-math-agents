import Mathlib

/-! Source: https://mathoverflow.net/questions/337833 -/

namespace OMA.S_mo_337833

/-- In the tangent spaces over k(x), V is the ambient tangent space at x,
U is the tangent space of the first pullback, W is the base tangent space,
and Z₁ and Z₂ are the base tangent subspaces. -/
theorem main :
    ∀ (K U V W : Type) [Field K]
      [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
      [AddCommGroup W] [Module K W] (Z₁ Z₂ : Submodule K W)
      (i : U →ₗ[K] V) (f : V →ₗ[K] W) (g : U →ₗ[K] Z₁),
      f.comp i = Z₁.subtype.comp g →
      Submodule.span K (Set.range (Z₂.mkQ ∘ f ∘ i)) = ⊤ →
      Function.Surjective g →
      Function.Surjective (Z₂.mkQ.comp f) := by sorry

end OMA.S_mo_337833
