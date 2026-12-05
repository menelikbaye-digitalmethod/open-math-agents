import OMAStatements.S_mo_451775
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_451775.main := by
  intro X _ U a ha ho hs P Q
  constructor
  · constructor
    · intro h u hu
      rw [mem_closure_iff] at h ⊢
      intro V hV huV
      obtain ⟨y, hy, hyp⟩ := h (a '' V) (ho _ hV) ⟨u, huV, hu⟩
      obtain ⟨v, hv, rfl⟩ := hy
      exact ⟨v, hv, hyp⟩
    · intro h
      obtain ⟨u, hu⟩ := hs Q
      subst Q
      exact (closure_minimal (Set.preimage_mono subset_closure) (isClosed_closure.preimage ha)) (h u rfl)
  · intro S f hf η s hg hη hS
    subst Q
    subst P
    apply (closure_minimal (s := ({η} : Set S)) (t := f ⁻¹' closure ({f η} : Set X)) _ (isClosed_closure.preimage hf))
    · rw [hg.def]
      trivial
    · apply Set.singleton_subset_iff.mpr
      exact subset_closure (Set.mem_singleton _)
