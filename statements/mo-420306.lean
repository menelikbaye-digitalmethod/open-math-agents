import Mathlib

/-! # Vanishing cycles and injectivity of the specialisation map
Source: https://mathoverflow.net/questions/420306
-/
open CategoryTheory Opposite
namespace OMA.S_mo_420306

abbrev Disk := Metric.ball (0 : ℂ) 1
def origin : Disk := ⟨0, by simp⟩

/-- The cohomological specialisation map associated to a retraction onto the
central fibre.  Here `H` may be any contravariant functor, such as a cohomology
functor. -/
def specialisation {X X₀ : Type} [TopologicalSpace X] [TopologicalSpace X₀]
    (r : C(X, X₀)) (H : TopCatᵒᵖ ⥤ Type) :
    H.obj (Opposite.op (TopCat.of X₀)) → H.obj (Opposite.op (TopCat.of X)) :=
  H.map (TopCat.ofHom r).op

/-- A product trivialization over the whole disk supplies a retraction onto the
central fibre, so the associated specialisation map is injective in every
cohomological degree. -/
theorem main : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Disk)) (e : X ≃ₜ Y × Disk), (∀ x, (e x).2 = f x) →
    ∃ r : C(X, {x : X // f x = origin}),
      (∀ x : {x : X // f x = origin}, r x.val = x) ∧
      ∀ H : TopCatᵒᵖ ⥤ Type, Function.Injective (specialisation r H) := by sorry

end OMA.S_mo_420306
