import Mathlib

/-! # Complex algebraic submersions
Source: https://mathoverflow.net/questions/297753
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OMA.S_mo_297753
universe u

/-- Scheme-theoretic descent formulation: a smooth surjection descends any
morphism that agrees on its two fibre-product projections. For smooth complex
varieties the fibre product is reduced, so agreement on complex points is
agreement of these morphisms. -/
theorem main : ∀ {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : X ⟶ Z),
    Smooth f → Surjective f →
    (pullback.fst f f ≫ g = pullback.snd f f ≫ g) →
    ∃! h : Y ⟶ Z, f ≫ h = g := by
  sorry

end OMA.S_mo_297753
