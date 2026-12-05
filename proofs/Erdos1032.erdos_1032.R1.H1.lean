import OMAReductions.R_Erdos1032_erdos_1032_R1

-- Credit: @Oceanswave
open Filter SimpleGraph

theorem OMA.solution : OMA.R_Erdos1032_erdos_1032_R1.H1 := by
  classical
  rintro ⟨d, hd, fam⟩
  have pd : 0 < (d : ℝ) := by positivity
  refine ⟨1 / d, by positivity, frequently_atTop.2 fun N => ?_⟩
  obtain ⟨n, hn, G, degs, bad, ⟨f, hf⟩, del⟩ := fam N
  have pn : 0 < n := by omega
  letI : Nonempty (Fin n) := ⟨⟨0, pn⟩⟩
  have chi : G.chromaticNumber = 4 :=
    chromaticNumber_eq_iff_colorable_not_colorable.mpr
      ⟨⟨Coloring.mk f (fun {_ _} => hf _ _)⟩, fun ⟨c⟩ => bad ⟨c, fun _ _ => c.valid⟩⟩
  have deg (v) : n ≤ d * G.degree v := by simpa [degree, neighborFinset_eq_filter] using degs v
  have color (u v) (h : G.Adj u v) : (G.deleteEdges {s(u,v)}).Colorable 3 := by
    obtain ⟨g, hg⟩ := del u v h
    exact ⟨Coloring.mk g fun {x y} e => hg x y e.1 (deleteEdges_adj.mp e).2⟩
  have three : 3 < G.chromaticNumber := by rw [chi]; decide
  refine ⟨n, by omega, G, ⟨⟨chi, ?_⟩, ?_⟩, ?_⟩
  · intro v
    obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).mp
      (pos_of_mul_pos_right (pn.trans_le (deg v)) (Nat.zero_le d))
    obtain ⟨c⟩ := color v w hw
    let H := (⊤ : G.Subgraph).deleteVerts {v}
    have col : H.coe.Colorable 3 := by
      refine ⟨Coloring.mk (fun x => c x.val) fun {x y} h => c.valid ⟨H.adj_sub h, ?_⟩⟩
      have hx : x.val ≠ v := x.property.2
      have hy : y.val ≠ v := y.property.2
      simp [hx, hy]
    exact col.chromaticNumber_le.trans_lt (by rwa [chromaticNumber_congr (Subgraph.topIso (G:=G))])
  · rintro e he
    induction e using Sym2.ind with | h u v => exact (color u v he).chromaticNumber_le.trans_lt three
  · obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    rw [hv, one_div, inv_mul_eq_div, div_le_iff₀ pd]
    exact_mod_cast (by simpa [Nat.mul_comm] using deg v : n ≤ G.degree v*d)
