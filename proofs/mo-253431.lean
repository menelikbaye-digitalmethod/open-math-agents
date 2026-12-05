import OMAStatements.S_mo_253431
import Mathlib
open OMA.S_mo_253431
theorem OMA.solution : type_of% @OMA.S_mo_253431.main := by
  classical
  intro n A B C
  have hn : ∀ s : Face n, neg A s ↔ s.val ⊆ remaining A := by
    intro s
    constructor
    · intro h v hv
      simp only [remaining, Finset.mem_filter, Finset.mem_univ, true_and]
      exact h ⟨{v}, by simp⟩ (by simpa using hv)
    · intro h t ht ha
      obtain ⟨v, hv⟩ := t.property
      have hh := h (ht hv)
      simp only [remaining, Finset.mem_filter, Finset.mem_univ, true_and] at hh
      exact hh (A.down (by simpa using hv) ha)
  refine ⟨hn, ?_⟩
  intro h
  by_cases hr : (remaining A).Nonempty
  · let r : Face n := ⟨remaining A, hr⟩
    have hnr : neg A r := (hn r).2 (by exact Finset.Subset.refl _)
    rcases h r hnr with hb | hc
    · left
      intro s hs
      exact B.down ((hn s).1 hs) hb
    · right
      intro s hs
      exact C.down ((hn s).1 hs) hc
  · left
    intro s hs
    obtain ⟨v, hv⟩ := s.property
    exact (hr ⟨v, (hn s).1 hs hv⟩).elim
