import FormalConjectures.ErdosProblems.«23»

/-! Each pentagon has a monochromatic side that is absent from the bipartite
subgraph. The pair of layer labels on any side recovers its pentagon. -/

open SimpleGraph Erdos23 Finset

theorem OMA.solution : type_of% @Erdos23.blowupC5_tight := by
  rintro n hn H _ ⟨color⟩
  let _ : NeZero n := ⟨hn.ne'⟩
  let vertex (p : Fin n × Fin n) (i : Fin 5) : Fin 5 × Fin n :=
    (i, ![p.1, p.2, p.1, p.2, p.1+p.2] i)
  have odd : ∀ f : Fin 5 → Fin 2, ∃ i, f i = f (i+1) := by decide
  classical
  rw [show n^2 = (univ : Finset (Fin n × Fin n)).card by simp [sq]]
  apply card_le_card_of_forall_subsingleton fun p e => ∃ i, e = s(vertex p i, vertex p (i+1))
  · intro p _
    obtain ⟨i, h⟩ := odd (color ∘ vertex p)
    refine ⟨_, mem_sdiff.2 ⟨mem_edgeFinset.2 ?_, fun ha => color.valid (mem_edgeFinset.1 ha) h⟩, i, rfl⟩
    exact ⟨by change vertex p i ≠ _; simp [vertex], .inl (.inl rfl)⟩
  · rintro e _ p ⟨_, i, rfl⟩ q ⟨_, j, h⟩
    fin_cases i <;> fin_cases j <;> simp_all [vertex, Prod.ext_iff, Fin.isValue]
    all_goals (obtain ⟨hx, hy⟩ := h; simp_all)
