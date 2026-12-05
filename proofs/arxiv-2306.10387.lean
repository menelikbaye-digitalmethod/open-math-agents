import OMAStatements.S_arxiv_2306_10387

open OMA.S_arxiv_2306_10387 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2306_10387.main) := by
  intro h
  let F : Finset (Finset (Fin 2)) := {∅, {(0 : Fin 2)}}
  have hbase : Base 1 2 = {(0 : Fin 2)} := by decide
  have hcard : F.card = 2 := by decide
  have hproj : ∀ X ∈ F, X ∩ Base 1 2 = X := by
    intro X hx
    have hx' : X = ∅ ∨ X = {(0 : Fin 2)} := by simpa [F] using hx
    rcases hx' with rfl | rfl <;> simp [hbase]
  have hF : External 1 4 F := by
    refine ⟨∅, Finset.disjoint_empty_left _, ?_, ?_, ?_⟩
    · rintro ⟨H, hsub, hH, _⟩
      have hc := Finset.card_le_card hsub
      omega
    · intro X _ hx hxF
      exfalso
      apply hxF
      have hs : X ⊆ {(0 : Fin 2)} := by simpa [hbase] using hx
      obtain hX | hX := Finset.subset_singleton_iff.mp hs
      · simp [F, hX]
      · simp [F, hX]
    · intro X hx Y hy he
      rwa [hproj X hx, hproj Y hy] at he
  have hmin := (h 1 4 (by decide)).2 2 (by decide) F hF
  omega
