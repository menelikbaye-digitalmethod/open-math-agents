import OMAStatements.S_arxiv_2112_00357

open OMA.S_arxiv_2112_00357

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_00357.main := by
  intro L derives fusion _ mono cut _
  have toNF (elim : ∀ a b, derives {fusion a b} a ∧ derives {fusion a b} b)
      (h : NFF derives fusion) : NF derives := by
    obtain ⟨a, ha⟩ := h
    refine ⟨a, fun b hab => ha b ?_⟩
    intro c
    apply cut {fusion a b} {a, b} _ c (hab c)
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact (elim _ _).1
    · exact (elim _ _).2
  refine ⟨fun introFusion elim => ⟨?_, toNF elim⟩, ?_⟩
  · rintro ⟨a, ha⟩
    refine ⟨a, fun b hab => ha b ?_⟩
    intro c
    apply cut {a, b} {fusion a b} _ c (hab c)
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact introFusion a b
  · intro elim h
    obtain ⟨a, ha⟩ := toNF elim h
    refine ⟨fun neg => ⟨a, ha (neg a)⟩, fun bottom hb => ha bottom ?_⟩
    intro c
    exact mono {bottom} {a, bottom} c (by simp) (hb c)
