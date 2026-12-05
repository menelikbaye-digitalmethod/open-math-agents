import OMAReductions.R_Erdos1032_erdos_1032_variants_five_R1

-- Credit: @Oceanswave
open Filter SimpleGraph

theorem OMA.solution : OMA.R_Erdos1032_erdos_1032_variants_five_R1.H1 := by
  classical
  rintro ⟨d, hd, fam⟩
  have pd : 0 < (d : ℝ) := by positivity
  refine ⟨1 / d, by positivity, frequently_atTop.2 fun N => ?_⟩
  obtain ⟨n, hn, G, degs, bad, ⟨f, hf⟩, del⟩ := fam N
  have pn : 0 < n := by omega
  letI : Nonempty (Fin n) := ⟨⟨0, pn⟩⟩
  have chi : G.chromaticNumber = 5 :=
    chromaticNumber_eq_iff_colorable_not_colorable.mpr
      ⟨⟨Coloring.mk f (fun {_ _} => hf _ _)⟩, fun ⟨c⟩ => bad ⟨c, fun _ _ => c.valid⟩⟩
  have deg (v) : n ≤ d * G.degree v := by simpa [degree, neighborFinset_eq_filter] using degs v
  have color (u v) (h : G.Adj u v) : (G.deleteEdges {s(u,v)}).Colorable 4 := by
    obtain ⟨g, hg⟩ := del u v h
    exact ⟨Coloring.mk g fun {x y} e => hg x y e.1 (deleteEdges_adj.mp e).2⟩
  have edge (e) (he : e ∈ G.edgeSet) : G.IsCriticalEdge e := by
    induction e using Sym2.ind with | h u v =>
      exact lt_of_le_of_lt (color u v he).chromaticNumber_le (by rw [chi]; decide)
  refine ⟨n, by omega, G, ⟨⟨chi, ?_⟩, edge⟩, ?_⟩
  · intro v
    have pos : 0 < G.degree v := by
      by_contra! h
      have bound := deg v
      simp [Nat.eq_zero_of_le_zero h] at bound
      omega
    obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).mp pos
    obtain ⟨c⟩ := color v w hw
    let H := (⊤ : G.Subgraph).deleteVerts {v}
    have col : H.coe.Colorable 4 := by
      refine ⟨Coloring.mk (fun x => c x.val) fun {x y} h => c.valid ⟨H.adj_sub h, ?_⟩⟩
      have hx : x.val ≠ v := x.property.2
      have hy : y.val ≠ v := y.property.2
      simp [hx, hy]
    exact lt_of_le_of_lt col.chromaticNumber_le (by rw [chromaticNumber_congr (Subgraph.topIso (G:=G)), chi]; decide)
  · obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    rw [hv, one_div, inv_mul_eq_div, div_le_iff₀ pd]
    exact_mod_cast (by simpa [Nat.mul_comm] using deg v : n ≤ G.degree v*d)
