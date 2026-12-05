import OMAStatements.S_mo_376767
import Mathlib
open OMA.S_mo_376767
 theorem OMA.solution : type_of% @OMA.S_mo_376767.main := by
  intro G A _ _ _ _ _ _ _ _ _ _ _ N _ hN _ s hs
  constructor
  · intro f hf hb
    have hb' : bd N (transfer N s f) := by
      obtain ⟨b,hc,he,hd⟩ := hb
      exact ⟨b,hc,fun g _ => he g trivial,hd⟩
    have ht : transfer N s f ∈ rel N := AddSubgroup.subset_closure (Or.inl hb')
    have hd : (∑ q, (tr (s q) f - f)) ∈ rel N := by
      apply AddSubgroup.sum_mem
      intro q _
      exact AddSubgroup.subset_closure (Or.inr ⟨s q,f,hf,rfl⟩)
    rw [Finset.sum_sub_distrib] at hd
    simp only [Finset.sum_const, Finset.card_univ] at hd
    change transfer N s f - _ ∈ rel N at hd
    simpa using (rel N).sub_mem ht hd
  · intro f hf
    refine ⟨f, ⟨hf.1,hf.2.1,fun g _ => hf.2.2 g trivial⟩, ?_⟩
    have he : transfer N s f = Fintype.card (G ⧸ N) • f := by
      simp [transfer, fun q => hf.2.2 (s q) trivial]
    rw [he,sub_self]
    exact ⟨fun _ => 0,continuous_const,by simp,by simp⟩
