import Mathlib

/-!
# Uniformization of universally Baire relations on the reals

Trevor Wilson, https://mathoverflow.net/questions/284934.
A uniformization is represented by its graph. Universal Baireness tests
continuous preimages in arbitrary topological spaces.
-/

namespace OMA.S_mo_284934

universe u

def HasBaireProperty {X : Type u} [TopologicalSpace X] (A : Set X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ IsMeagre ((A \ U) ∪ (U \ A))

def UniversallyBaire (R : Set (ℝ × ℝ)) : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (f : X → ℝ × ℝ),
    Continuous f → HasBaireProperty (f ⁻¹' R)

theorem main : ∀ R : Set (ℝ × ℝ), UniversallyBaire.{u} R →
    ∃ S : Set (ℝ × ℝ), UniversallyBaire.{u} S ∧ S ⊆ R ∧
      ∀ x : ℝ, (∃ y : ℝ, (x, y) ∈ R) → ∃! y : ℝ, (x, y) ∈ S := by
  sorry

end OMA.S_mo_284934
