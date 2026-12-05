import FormalConjectures.WrittenOnTheWallII.Test

open SimpleGraph Walk

theorem OMA.solution : type_of% @WrittenOnTheWallII.Test.petersen_girth := by
  obtain ⟨a, ⟨p,u⟩, h⟩ := (by simp_rw [isCycle_def, isTrail_def]; decide +kernel :
    ∃ a, ∃ p : {p : petersenGraph.Walk a a // p.length = 5}, p.1.IsCycle)
  obtain ⟨b,q,hq,e⟩ := exists_girth_eq_length.2 (· _ h)
  exact eq_of_le_of_not_lt (by simpa [u] using h.girth_le_length) fun l =>
    hq.1.2 ((by decide +kernel : ∀ a (p : {p : petersenGraph.Walk a a // p.length < 5}),
      p.1.edges.Nodup → p.1 = nil) b ⟨q,e ▸ l⟩ hq.1.1.1)
