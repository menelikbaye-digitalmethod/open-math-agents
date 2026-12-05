import Mathlib

/-!
Title: Day convolution on the category of copresheaves on the opposite of a monoidal closed category
Source: https://mathoverflow.net/questions/245392

The proposed general assertion is false for the terminal symmetric monoidal
category.  In that case the copresheaf category is `Type`, Day convolution is
cartesian product, and co-closedness would require that tensoring with every
object have a left adjoint.  The displayed proposition is the corresponding
full hom-set formulation for tensoring with `Bool`.
-/
namespace OMA.S_mo_245392

theorem main : ¬ ∃ (G : Type → Type),
    ∀ (X Y : Type), Nonempty ((G X → Y) ≃ (X → Bool × Y)) := by
  sorry

end OMA.S_mo_245392
