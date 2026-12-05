import OMAReductions.R_opg_monochromatic_reachability_vs_rainbow_triangles_R1_H2_R1

-- Step opg-monochromatic-reachability-vs-rainbow-triangles.R1.H2.R1.H1: hypothesis H1 of reduction opg-monochromatic-reachability-vs-rainbow-triangles.R1.H2.R1

/-! A vertex v of maximum out-degree beats every other vertex: if w -> v, then w also beats everything v beats (else a directed triangle), so out(w) contains out(v) and v, contradicting maximality. Each w is then reached by the single arc v -> w, which is monochromatic. -/

theorem OMA.solution : OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R1_H2_R1.H1 := by
  classical
  intro V _ _ G col hT _ hno
  right
  obtain ⟨v, -, hv⟩ := Finset.exists_max_image (Finset.univ : Finset V)
    (fun x => (Finset.univ.filter (G.Adj x)).card) Finset.univ_nonempty
  have hbeat : ∀ w, w ≠ v → G.Adj v w := by
    intro w hwv
    by_contra hvw
    have hwv' : G.Adj w v := (hT.2 w v hwv).2 hvw
    have hsub : insert v (Finset.univ.filter (G.Adj v)) ⊆ Finset.univ.filter (G.Adj w) := by
      intro x hx
      rw [Finset.mem_insert] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rcases hx with rfl | hx
      · exact hwv'
      · have hxw : x ≠ w := by rintro rfl; exact hvw hx
        by_contra hwx
        have hxw' : G.Adj x w := (hT.2 x w hxw).2 hwx
        exact hno ⟨w, v, x, hwv', hx, hxw'⟩
    have hnotin : v ∉ Finset.univ.filter (G.Adj v) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hT.1 v
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnotin] at h1
    have h2 := hv w (Finset.mem_univ _)
    omega
  refine ⟨v, fun w hw => ?_⟩
  exact ⟨col v w, Relation.TransGen.single ⟨hbeat w hw, rfl⟩⟩
