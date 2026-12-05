import Mathlib

/-!
Continuity and openness of the map from continuous maps into a product to
the product of the two continuous mapping spaces, with compact-open topologies.
Source: https://mathoverflow.net/questions/473681
-/

open Topology

namespace OMA.S_mo_473681

def split {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y × Z)) : C(X, Y) × C(X, Z) :=
  (ContinuousMap.fst.comp f, ContinuousMap.snd.comp f)

theorem main :
    (∀ (X Y Z : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y)
      (_ : TopologicalSpace Z), Continuous (split (X := X) (Y := Y) (Z := Z))) ∧
    ¬ (∀ (X Y Z : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y)
      (_ : TopologicalSpace Z), IsOpenMap (split (X := X) (Y := Y) (Z := Z))) := by sorry

end OMA.S_mo_473681
