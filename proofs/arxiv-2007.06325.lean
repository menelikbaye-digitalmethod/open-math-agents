import OMAStatements.S_arxiv_2007_06325

-- Problem: Proposition 2 of Loehne, Approximate Vertex Enumeration (arXiv 2007.06325)
-- Upstream: formal-conjectures statements/arxiv-2007.06325.lean (declaration OMA.S_arxiv_2007_06325.main)
-- Proof: the forward direction takes v = u. For the converse, if some vertex is outside Q, separate
-- it from the closed convex set Q by a linear functional f and take the vertex u maximizing f; its
-- covering point v has f v < f u, while the rest of U has f ≤ f u, so writing u on a segment from v
-- forces u into the convex hull of the other vertices, against convex position.

namespace OMA.P_arxiv_2007_06325

open Set OMA.S_arxiv_2007_06325
open scoped Pointwise

variable {n : ℕ}

theorem vertex_mem (U V : Finset (EuclideanSpace ℝ (Fin n)))
    (hpos : ∀ u ∈ U, u ∉ convexHull ℝ ((U : Set _) \ {u}))
    (hcov : ∀ u ∈ U, ∃ v ∈ convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))), Covers U u v) :
    (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))) := by
  intro u0 hu0
  by_contra hq
  have hQc : IsClosed (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n)))) :=
    V.finite_toSet.isClosed_convexHull ℝ
  obtain ⟨f, s, hfQ, hsx⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hQc hq
  obtain ⟨u, hu, hmax⟩ := U.exists_max_image (fun x => f x) ⟨u0, hu0⟩
  have hu0le : f u0 ≤ f u := hmax u0 hu0
  obtain ⟨v, hv, hc⟩ := hcov u hu
  have hfv : f v < f u := by have := hfQ v hv; linarith
  unfold Covers at hc
  have hhalf : convexHull ℝ ((U : Set (EuclideanSpace ℝ (Fin n))) \ {u}) ⊆ {w | f w ≤ f u} := by
    apply convexHull_min
    · intro w hw
      exact hmax w hw.1
    · exact convex_halfSpace_le f.toLinearMap.isLinear _
  rcases ((U : Set (EuclideanSpace ℝ (Fin n))) \ {u}).eq_empty_or_nonempty with he | hne
  · rw [he, insert_empty_eq, convexHull_singleton, mem_singleton_iff] at hc
    rw [hc] at hfv
    exact lt_irrefl _ hfv
  · rw [convexHull_insert hne, mem_convexJoin] at hc
    obtain ⟨v', hv', w, hw, a, b, ha, hb, hab, hu_eq⟩ := hc
    rw [mem_singleton_iff] at hv'
    subst hv'
    have hfw : f w ≤ f u := hhalf hw
    have hlin : f u = a * f v' + b * f w := by
      rw [← hu_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rcases ha.eq_or_lt with ha0 | hapos
    · have hb1 : b = 1 := by linarith
      rw [← ha0, hb1, zero_smul, one_smul, zero_add] at hu_eq
      exact hpos u hu (hu_eq ▸ hw)
    · have : a * f v' < a * f u := mul_lt_mul_of_pos_left hfv hapos
      have : b * f w ≤ b * f u := mul_le_mul_of_nonneg_left hfw hb
      have : f u = (a + b) * f u := by rw [hab, one_mul]
      linarith

end OMA.P_arxiv_2007_06325

open OMA.P_arxiv_2007_06325 OMA.S_arxiv_2007_06325 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2007_06325.main := by
  intro n U V ε hε hpos
  dsimp only
  constructor
  · rintro ⟨hPQ, hQP⟩
    refine ⟨(subset_convexHull ℝ _).trans hQP, fun u hu => ⟨u, hPQ (subset_convexHull ℝ _ hu), ?_⟩⟩
    exact subset_convexHull ℝ _ (Set.mem_insert u _)
  · rintro ⟨hV, hcov⟩
    refine ⟨convexHull_min (vertex_mem U V hpos hcov) (convex_convexHull ℝ _), ?_⟩
    exact convexHull_min hV ((convex_convexHull ℝ _).smul _)
