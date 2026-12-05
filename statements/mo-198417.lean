import Mathlib

/-!
# Reconstruction from the Hadwiger graph of connected sets

Source: https://mathoverflow.net/questions/198417
Author: Dominic van der Zypen

The vertices of the Hadwiger graph are nonempty connected vertex
sets. Two such sets are adjacent when they are disjoint and some
edge in the original graph joins them.
-/

namespace OMA.S_mo_198417

universe u v

def ConnectedSets {V : Type u} (G : SimpleGraph V) :=
  {S : Set V // S.Nonempty ∧ (G.induce S).Connected}

def hadwiger {V : Type u} (G : SimpleGraph V) : SimpleGraph (ConnectedSets G) where
  Adj S T := Disjoint S.val T.val ∧ ∃ x ∈ S.val, ∃ y ∈ T.val, G.Adj x y
  symm := ⟨by
    rintro S T ⟨h, x, hx, y, hy, hxy⟩
    exact ⟨h.symm, y, hy, x, hx, hxy.symm⟩⟩
  loopless := ⟨by
    rintro S ⟨h, x, hx, _⟩
    exact (Set.disjoint_left.mp h hx) hx⟩

theorem main :
    ∀ (V : Type u) (W : Type v) [Infinite V] [Infinite W]
      (G : SimpleGraph V) (H : SimpleGraph W), G.Connected → H.Connected →
      Nonempty (hadwiger G ≃g hadwiger H) → Nonempty (G ≃g H) := by
  sorry

end OMA.S_mo_198417
