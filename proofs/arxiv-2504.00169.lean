import OMAStatements.S_arxiv_2504_00169

open OMA.S_arxiv_2504_00169

private def g1 (v : Fin 5) : Fin 2 := if v = 0 ∨ v = 4 then 1 else 0
private def g2 (v : Fin 5) : Fin 2 := if v = 1 ∨ v = 2 then 1 else 0
private def p1 (v : Fin 4) : Fin 2 := if v.1 < 2 then 0 else 1
private def p2 (v : Fin 4) : Fin 2 := if v.1 % 2 = 0 then 0 else 1

private lemma emp {n t : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (h : n < t) : connectedSets G t = ∅ :=
  Finset.filter_eq_empty_iff.2 fun s _ hs => by have := s.card_le_univ; simp at this; omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_00169.main := by
  have hg : ∀ t : Fin 6, multisetComposition gem g1 t = multisetComposition gem g2 t := by decide +kernel
  have hp : ∀ (t : Fin 5) (a : Fin 2), sumComposition (SimpleGraph.pathGraph 4) p1 t a =
      sumComposition (SimpleGraph.pathGraph 4) p2 t a := by decide +kernel
  refine ⟨⟨g1, g2, fun t => if ht : t < 6 then hg ⟨t, ht⟩ else by simp [multisetComposition, emp gem (show 5 < t by omega)], ?_⟩,
    ⟨p1, p2, fun t a => if ht : t < 5 then hp ⟨t, ht⟩ a else by simp [sumComposition, emp (SimpleGraph.pathGraph 4) (show 4 < t by omega)], ?_⟩⟩
  · rintro ⟨e, he⟩
    have he4 : e 4 = 4 := (by decide : ∀ u : Fin 5, (∀ v, v ≠ u → gem.Adj u v) → u = 4) (e 4) fun v hv => by
      have hw := e.map_rel_iff (a := 4) (b := e.symm v)
      rw [e.apply_symm_apply] at hw
      exact hw.2 ⟨fun h => hv (by rw [h, e.apply_symm_apply]), .inl rfl⟩
    have h4 := he 4; rw [he4] at h4; exact absurd h4 (by decide)
  · rintro ⟨e, he⟩
    exact (by decide : ∀ u v : Fin 4, (SimpleGraph.pathGraph 4).Adj u v → p2 u ≠ p2 v) (e 0) (e 1)
      (e.map_rel_iff.2 (by decide)) (by rw [← he 0, ← he 1]; rfl)
