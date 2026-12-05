import OMAStatements.S_mo_337619
import Mathlib

open OMA.S_mo_337619

theorem OMA.solution : type_of% @OMA.S_mo_337619.main := by
  intro n m A B candidates hc
  have htest : ∀ f, test A B f = true ↔ NodesOK A B f ∧ LinksOK A B f (Crossing B f) := by
    intro f
    simp [test, NodesOK, LinksOK, and_assoc]
  constructor
  · intro f hf
    apply (htest f).mp
    exact List.find?_some hf
  · constructor
    · intro hn h
      obtain ⟨f, g, hnodes, hlinks⟩ := h
      have ht : test A B f = true := (htest f).mpr ⟨hnodes, by
        intro a c hac he
        obtain ⟨hne, hsub, hlt⟩ := hlinks a c hac he
        refine ⟨hne.mono hsub, Finset.Subset.rfl, hlt.trans_le ?_⟩
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro p _ _; exact B.link_nonneg _ _)⟩
      have hh := (List.find?_eq_none.mp hn) f (hc f)
      simp [ht] at hh
    · intro hn
      cases h : search A B candidates with
      | none => rfl
      | some f =>
        exfalso
        have ht : test A B f = true := List.find?_some h
        exact hn ⟨f, Crossing B f, (htest f).mp ht⟩
