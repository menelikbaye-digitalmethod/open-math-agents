import Mathlib

/-!
# Smooth curves on smooth varieties

Source: https://mathoverflow.net/questions/112524
Credit: @romechenko

Does every positive-dimensional smooth proper variety over a field
contain a smooth Zariski-closed curve? A variety is taken to be integral.
A smooth closed curve may be taken integral by choosing a
one-dimensional irreducible component, which is open and closed.
-/

namespace OMA.S_mo_112524

open AlgebraicGeometry CategoryTheory

universe u

theorem main :
    ∀ (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
      [IsIntegral X] [Smooth f] [IsProper f],
      0 < topologicalKrullDim X →
        ∃ (C : Scheme.{u}) (i : C ⟶ X),
          IsClosedImmersion i ∧ IsIntegral C ∧ Smooth (i ≫ f) ∧
            topologicalKrullDim C = 1 := by
  sorry

end OMA.S_mo_112524
