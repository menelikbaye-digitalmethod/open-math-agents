import OMAStatements.S_mo_149684
import Mathlib

/-!
Proof of mo-149684. Lemma: a set `C` is a spanning circuit of `M` iff `C` is a nonempty subset
of the ground set and `C \ {e}` is a basis for every `e ∈ C` (a spanning circuit minus a point is
independent with the same closure; conversely `C` properly contains a basis, so it is
dependent, and all its maximal proper subsets are independent). Apply the lemma to `M` and to
`M✶`, and use that `B` is a basis of `M✶` iff `E \ B` is a basis of `M`; for `e ∈ C ⊆ E`,
`E \ (C \ {e}) = insert e (E \ C)`.
Credit: @yhay81
-/

open Set
open scoped Matroid

private theorem key {α : Type*} (M : Matroid α) (C : Set α) :
    (M.IsCircuit C ∧ M.Spanning C) ↔
      (C.Nonempty ∧ C ⊆ M.E ∧ ∀ e ∈ C, M.IsBase (C \ {e})) := by
  constructor
  · rintro ⟨hC, hS⟩
    refine ⟨hC.nonempty, hC.subset_ground, fun e he => ?_⟩
    have hI : M.Indep (C \ {e}) :=
      (Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep.1 hC).2 e he
    apply hI.isBase_of_spanning
    rw [Matroid.spanning_iff_closure_eq (diff_subset.trans hC.subset_ground),
      hC.closure_sdiff_singleton_eq e]
    exact (Matroid.spanning_iff_closure_eq hC.subset_ground).1 hS
  · rintro ⟨⟨e, he⟩, hE, hB⟩
    refine ⟨Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep.2 ⟨?_, fun f hf => (hB f hf).indep⟩,
      (hB e he).spanning.superset diff_subset hE⟩
    rw [← Matroid.not_indep_iff hE]
    intro hI
    have := (hB e he).eq_of_subset_indep hI diff_subset
    have : e ∈ C \ {e} := by rw [this]; exact he
    simp at this

theorem OMA.solution : type_of% @OMA.S_mo_149684.main := by
  intro α M
  constructor
  · rintro ⟨C, h1, h2, h3, h4⟩
    obtain ⟨hne, hE, hB⟩ := (key M C).1 ⟨h1, h2⟩
    obtain ⟨-, -, hB'⟩ := (key M✶ C).1 ⟨h3, h4⟩
    refine ⟨C, hne, hE, fun e he => ⟨hB e he, ?_⟩⟩
    have := (Matroid.dual_isBase_iff' (M := M)).1 (hB' e he)
    have heq : M.E \ (C \ {e}) = insert e (M.E \ C) := by
      ext x
      constructor
      · rintro ⟨hx, hx'⟩
        by_cases hxe : x = e
        · exact Or.inl hxe
        · exact Or.inr ⟨hx, fun hxC => hx' ⟨hxC, hxe⟩⟩
      · rintro (rfl | ⟨hx, hxC⟩)
        · exact ⟨hE he, fun h => h.2 rfl⟩
        · exact ⟨hx, fun h => hxC h.1⟩
    rw [← heq]; exact this.1
  · rintro ⟨C, hne, hE, h⟩
    have h1 := (key M C).2 ⟨hne, hE, fun e he => (h e he).1⟩
    have h2 := (key M✶ C).2 ⟨hne, hE, fun e he => by
      rw [Matroid.dual_isBase_iff' (M := M)]
      refine ⟨?_, diff_subset.trans hE⟩
      have heq : M.E \ (C \ {e}) = insert e (M.E \ C) := by
        ext x
        constructor
        · rintro ⟨hx, hx'⟩
          by_cases hxe : x = e
          · exact Or.inl hxe
          · exact Or.inr ⟨hx, fun hxC => hx' ⟨hxC, hxe⟩⟩
        · rintro (rfl | ⟨hx, hxC⟩)
          · exact ⟨hE he, fun h => h.2 rfl⟩
          · exact ⟨hx, fun h => hxC h.1⟩
      rw [heq]; exact (h e he).2⟩
    exact ⟨C, h1.1, h1.2, h2.1, h2.2⟩
