import Mathlib

/-!
# Cofinality for natural transformations

Source: https://mathoverflow.net/questions/370486
Credit: @harryxo

The question asks for a condition ensuring that postcomposition with a natural
transformation between diagrams induces a bijection on cones at every vertex.
A sufficient condition is that the transformation have isomorphism components
on the image of an initial functor into the diagram category.

Formalization notes
* A cone at a fixed vertex is a natural transformation from the constant diagram
  at that vertex. The conclusion concerns postcomposition itself.
* An initial functor is the limit-side version of a cofinal functor. Its
  costructured arrow category over each object must be nonempty and connected.
* The condition allows noninvertible components away from the image of the
  initial functor. Neither diagram is assumed to have a limit.
-/

open CategoryTheory

namespace OMA.S_mo_370486

universe uI uC uD vI vC vD

theorem main : ∀ {I : Type uI} {C : Type uC} {D : Type uD}
    [Category.{vI} I] [Category.{vC} C] [Category.{vD} D]
    (J : I ⥤ C) [J.Initial] {F G : C ⥤ D} (η : F ⟶ G)
    (_ : ∀ i : I, IsIso (η.app (J.obj i))) (X : D),
    Function.Bijective (fun α : (Functor.const C).obj X ⟶ F => α ≫ η) := by
  sorry

end OMA.S_mo_370486
