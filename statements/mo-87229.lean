import Mathlib

/-!
# Homogeneous dyadic compact spaces of weight continuum

Source: https://mathoverflow.net/questions/87229

When the continuum lies strictly between aleph-one and its power set cardinal, the question asks
whether there is a zero-dimensional homogeneous dyadic compact Hausdorff space of weight continuum
that is not homeomorphic to the Cantor cube of that weight.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_87229

open Cardinal

universe u

/-- The weight is the least cardinality of a topological basis. -/
def HasWeight (X : Type u) [TopologicalSpace X] (κ : Cardinal.{u}) : Prop :=
  (∃ B : Set (Set X), TopologicalSpace.IsTopologicalBasis B ∧ Cardinal.mk B = κ) ∧
    ∀ B : Set (Set X), TopologicalSpace.IsTopologicalBasis B → κ ≤ Cardinal.mk B

/-- A dyadic space is a continuous image of a product of discrete two-point spaces. -/
def IsDyadic (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (I : Type u) (f : (I → Bool) → X), Continuous f ∧ Function.Surjective f

theorem main :
    aleph 1 < continuum →
    continuum < (2 : Cardinal.{u}) ^ aleph 1 →
    ∃ (X : Type u) (_ : TopologicalSpace X),
      CompactSpace X ∧ T2Space X ∧
      (∃ B : Set (Set X), TopologicalSpace.IsTopologicalBasis B ∧ ∀ U ∈ B, IsClopen U) ∧
      (∀ x y : X, ∃ e : X ≃ₜ X, e x = y) ∧ IsDyadic X ∧ HasWeight X continuum ∧
      (∀ I : Type u, Cardinal.mk I = continuum → IsEmpty (X ≃ₜ (I → Bool))) := by
  sorry

end OMA.S_mo_87229
