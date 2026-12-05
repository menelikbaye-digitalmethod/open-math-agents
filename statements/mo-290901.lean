import Mathlib

/-! # How to "intersect" or "refine" a pair of abstract simplicial complexes
Source: https://mathoverflow.net/questions/290901 -/
namespace OMA.S_mo_290901
/-- An abstract simplicial complex on its vertex type, including the empty face. -/
structure Complex (V : Type) where
  faces : Set (Finset V)
  empty_mem : ∅ ∈ faces
  singleton_mem : ∀ v : V, {v} ∈ faces
  downward : ∀ {s t : Finset V}, s ∈ faces → t ⊆ s → t ∈ faces
/-- A vertex-injective simplicial map, not necessarily reflecting faces. -/
def Embeds {V W : Type} (A : Complex V) (B : Complex W) : Prop :=
  ∃ f : V ↪ W, ∀ s ∈ A.faces, s.map f ∈ B.faces
/-- A greatest common lower bound under injective simplicial maps. -/
theorem main :
    ∀ {V W : Type} (S : Complex V) (T : Complex W),
      ∃ (U : Type) (A : Complex U), Embeds A S ∧ Embeds A T ∧
        ∀ (X : Type) (B : Complex X), Embeds B S → Embeds B T → Embeds B A := by
  sorry
end OMA.S_mo_290901
