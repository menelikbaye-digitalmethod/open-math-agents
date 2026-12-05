import Mathlib

/-!
# In how many ways can one extend the zero section of the affine line with a double origin

Source: https://mathoverflow.net/questions/214503
Credit: @marcusbuffett
-/

namespace OMA.S_mo_214503

open scoped BigOperators

open CategoryTheory AlgebraicGeometry Set

noncomputable abbrev base : Scheme := Spec (CommRingCat.of ℤ)
noncomputable abbrev line : Scheme := Spec (CommRingCat.of (Polynomial ℤ))

noncomputable def generic : Spec (CommRingCat.of ℚ) ⟶ base :=
  Spec.map (CommRingCat.ofHom (Int.castRingHom ℚ))

noncomputable def origin : base ⟶ line :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℤ)))

noncomputable def lineProjection : line ⟶ base :=
  Spec.map (CommRingCat.ofHom (Polynomial.C : ℤ →+* Polynomial ℤ))

/-- The two affine line charts of the doubled line cover it, and the chosen
generic origin in the first chart lies outside the second chart. With these
chart properties there is exactly one section extending the chosen origin. -/
theorem main :
    ∀ (X : Scheme) (p : X ⟶ base) (j₀ j₁ : line ⟶ X)
      [IsOpenImmersion j₀] [IsOpenImmersion j₁],
      j₀ ≫ p = lineProjection →
      range j₀ ∪ range j₁ = univ →
      Disjoint (range (generic ≫ origin ≫ j₀)) (range j₁) →
      ∃! s : base ⟶ X, s ≫ p = 𝟙 base ∧ generic ≫ s = generic ≫ origin ≫ j₀ := by sorry

end OMA.S_mo_214503
