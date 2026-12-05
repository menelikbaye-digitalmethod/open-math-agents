import Mathlib
/-! # Sheafification in an arbitrary category
https://mathoverflow.net/questions/385627

We test recovery from the indexed stalk objects on the subclass of complete lattices,
viewed as thin categories. Functors on the opposite open-set poset are antitone maps;
the sheaf limit is the meet over the cover (compatibility is automatic). A stalk
colimit is the join over the neighborhoods. Reflection into the sheaves is the
least sheaf majorizing the presheaf in pointwise order.
-/
namespace OMA.S_mo_385627
open TopologicalSpace
abbrev PSh (X L : Type) [TopologicalSpace X] [CompleteLattice L] := (Opens X)ᵒᵈ →o L

def Sheaf {X L : Type} [TopologicalSpace X] [CompleteLattice L] (F : PSh X L) : Prop :=
  ∀ S : Set (Opens X), F (OrderDual.toDual (sSup S)) = ⨅ U : S, F (OrderDual.toDual U.val)

def stalks {X L : Type} [TopologicalSpace X] [CompleteLattice L] (F : PSh X L) (x : X) : L :=
  ⨆ U : {U : Opens X // x ∈ U}, F (OrderDual.toDual U.val)

theorem main : ∀ (X L : Type) [TopologicalSpace X] [CompleteLattice L],
    ∃ R : (X → L) → PSh X L, ∀ F : PSh X L,
      Sheaf (R (stalks F)) ∧ F ≤ R (stalks F) ∧ ∀ G, Sheaf G → F ≤ G → R (stalks F) ≤ G := by sorry
end OMA.S_mo_385627
