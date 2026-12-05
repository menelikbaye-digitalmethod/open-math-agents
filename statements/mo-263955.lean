import Mathlib

/-!
The topology on continuous maps induced by a topology on the open sets.
The exponential property in Top uses the Sierpiński space. The second part
asks what follows from compactness and Hausdorffness of the topology alone,
even when the space of opens is a finite Hausdorff space.
Source: https://mathoverflow.net/questions/263955
-/

open Set TopologicalSpace Topology

namespace OMA.S_mo_263955

abbrev onMaps {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (t : TopologicalSpace (Opens X)) : TopologicalSpace C(X, Y) :=
  generateFrom {s | ∃ U : Set (Opens X), @IsOpen _ t U ∧
    ∃ V : Opens Y, s = {f | Opens.comap f V ∈ U}}

def sierpinskiExponential {X : Type} [TopologicalSpace X]
    (t : TopologicalSpace (Opens X)) : Prop :=
  ∀ (Z : Type) (tZ : TopologicalSpace Z) (g : Z → Opens X),
    @Continuous Z (Opens X) tZ t g ↔
      Continuous (fun p : Z × X => p.2 ∈ g p.1)

theorem main :
    (∀ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y)
      (t : TopologicalSpace (Opens X)), @T2Space _ t → sierpinskiExponential t →
        @CompactSpace C(X, Y) (onMaps t) ∧ @T2Space C(X, Y) (onMaps t)) ∧
    ¬ (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
      [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] [Finite (Opens X)]
      (t : TopologicalSpace (Opens X)), @CompactSpace _ t → @T2Space _ t →
        @CompactSpace C(X, Y) (onMaps t)) := by sorry

end OMA.S_mo_263955
