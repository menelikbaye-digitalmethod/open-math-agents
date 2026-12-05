import OMAReductions.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2
import Mathlib

/-! Proof of opg-monochromatic-reachability-vs-rainbow-triangles.R2.H1.
In any finite nonempty tournament with a monochromatic coloring, a vertex of maximum
out-degree (Landau's king theorem) reaches every other vertex in at most two steps. -/

theorem OMA.solution :
    OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2.H1 := by
  classical
  intro V _ _ G col hT ⟨k₀, hcol⟩
  right
  let out (v : V) : Finset V := Finset.univ.filter (fun u => G.Adj v u)
  obtain ⟨v, _, hvmax⟩ := Finset.exists_max_image Finset.univ (fun x => (out x).card)
    Finset.univ_nonempty
  refine ⟨v, fun w hw => ⟨k₀, ?_⟩⟩
  by_cases hvw : G.Adj v w
  · exact Relation.TransGen.single ⟨hvw, hcol v w⟩
  · have hwv : G.Adj w v := (hT.2 w v hw).mpr hvw
    by_contra hnot
    have hsub : insert v (out v) ⊆ out w := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwv⟩
      · have hvu : G.Adj v u := (Finset.mem_filter.mp hu').2
        have huw_not : ¬ G.Adj u w := fun huw =>
          hnot (Relation.TransGen.trans (Relation.TransGen.single ⟨hvu, hcol v u⟩)
            (Relation.TransGen.single ⟨huw, hcol u w⟩))
        have huw_ne : w ≠ u := fun h => hvw (h ▸ hvu)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hT.2 w u huw_ne).mpr huw_not⟩
    have hv_not_mem : v ∉ out v := by
      simp [out, hT.1 v]
    have hcard_lt : (out v).card < (out w).card := by
      have h1 : (out v).card + 1 = (insert v (out v)).card := (Finset.card_insert_of_notMem hv_not_mem).symm
      have h2 := Finset.card_le_card hsub
      omega
    have hle := hvmax w (Finset.mem_univ w)
    omega
