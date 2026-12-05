import Mathlib

/-!
# Compact-open topology for partial maps

Source: https://mathoverflow.net/questions/460020
Credit: @marcusbuffett
-/

open Set

namespace OMA.S_mo_460020

/-- Open sets avoiding the undefined point are exactly the opens of the
original codomain. The only open set containing that point is the whole space. -/
abbrev partialTarget (Y : Type*) [TopologicalSpace Y] : TopologicalSpace (Option Y) where
  IsOpen U := IsOpen (Option.some ⁻¹' U) ∧ (none ∈ U → U = univ)
  isOpen_univ := ⟨by simp, fun _ => rfl⟩
  isOpen_inter U V hU hV := ⟨hU.1.inter hV.1, fun h => by
    rw [hU.2 h.1, hV.2 h.2, univ_inter]⟩
  isOpen_sUnion H hH := ⟨by
    rw [preimage_sUnion]
    exact isOpen_iUnion fun U => isOpen_iUnion fun hU => (hH U hU).1,
    fun h => by
      obtain ⟨U, hU, hn⟩ := mem_sUnion.1 h
      apply eq_univ_of_univ_subset
      rw [← (hH U hU).2 hn]
      exact subset_sUnion_of_mem hU⟩

noncomputable def totalize {X Y : Type*} (D : Set X) (f : D → Y) (x : X) : Option Y := by
  classical
  exact if h : x ∈ D then some (f ⟨x, h⟩) else none

/-- This totalization requires an open domain and continuity on that domain.
For a compact set K, a nontrivial compact-open subbasic constraint is
precisely that K be contained in the domain and its image lie in the specified
open subset of the original codomain. -/
theorem main :
    ∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (D : Set X) (f : D → Y),
      let _ : TopologicalSpace (Option Y) := partialTarget Y
      (Continuous (totalize D f) ↔ IsOpen D ∧ Continuous f) ∧
      (∀ K : Set X, IsCompact K → ∀ U : Set (Option Y), IsOpen U →
        (totalize D f '' K ⊆ U ↔
          U = univ ∨ ∀ x, x ∈ K → ∃ hx : x ∈ D, f ⟨x, hx⟩ ∈ Option.some ⁻¹' U)) := by
  sorry

end OMA.S_mo_460020
