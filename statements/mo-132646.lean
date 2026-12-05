import Mathlib
/-! # THC situations and the projection formula
https://mathoverflow.net/questions/132646 -/
namespace OMA.S_mo_132646
open CategoryTheory MonoidalCategory
/-- With a further right adjoint to the pushforward, the right-adjoint projection formula is equivalent to a comparison of internal homs. -/
theorem main : ∀ {V D : Type*} [Category V] [Category D]
    [MonoidalCategory V] [MonoidalCategory D] [MonoidalClosed V] [MonoidalClosed D]
    (F : V ⥤ D) (G : D ⥤ V) (U : V ⥤ D), Nonempty (F ⊣ G) → Nonempty (G ⊣ U) → ∀ A : D,
    Nonempty (tensorLeft (G.obj A) ≅ F ⋙ tensorLeft A ⋙ G) ↔
    Nonempty (ihom (G.obj A) ≅ U ⋙ ihom A ⋙ G) := by sorry
end OMA.S_mo_132646
