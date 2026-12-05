import OMAStatements.S_mo_327769

open OMA.S_mo_327769
open Matrix SimpleGraph Finset
open scoped Matrix

private theorem incidenceEntry {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (e : G.edgeSet) :
    incidence G v e = G.incMatrix ℝ v e.val := by
  classical
  rw [G.incMatrix_apply']
  by_cases h : v ∈ e.val <;> simp [incidence, G.edge_mem_incidenceSet_iff, h]

private theorem incidenceRows {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet] :
    incidence G * (incidence G)ᵀ = G.degMatrix ℝ + G.adjMatrix ℝ := by
  classical
  have hproduct : incidence G * (incidence G)ᵀ = G.incMatrix ℝ * (G.incMatrix ℝ)ᵀ := by
    ext v w
    simp only [Matrix.mul_apply, Matrix.transpose_apply, incidenceEntry]
    let term (e : Sym2 V) := G.incMatrix ℝ v e * G.incMatrix ℝ w e
    change ∑ e : G.edgeSet, term e.val = ∑ e : Sym2 V, term e
    calc
      _ = ∑ e ∈ (Finset.univ.filter fun e : Sym2 V => e ∈ G.edgeSet), term e := by
        apply Finset.sum_bij (fun e _ => e.val)
        · intro e _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.property⟩
        · intro e _ f _ h
          exact Subtype.ext h
        · intro e he
          exact ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩
        · intro e _
          rfl
      _ = _ := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro e _ he
        have hn : e ∉ G.edgeSet := fun hm => he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
        unfold term
        rw [G.incMatrix_of_notMem_incidenceSet fun hm => hn hm.1, zero_mul]
  rw [hproduct, G.incMatrix_mul_transpose]
  ext v w
  by_cases h : v = w
  · subst w
    simp [SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply]
  · simp [h, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply]

private theorem incidenceColumns {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (incidence G)ᵀ * incidence G = lineMatrix G + 2 • (1 : Matrix G.edgeSet G.edgeSet ℝ) := by
  classical
  ext e f
  by_cases heq : e = f
  · subst f
    have hdiag := G.incMatrix_transpose_mul_diag (R := ℝ) (e := e.val)
    rw [if_pos e.property] at hdiag
    have hdiag' : ((incidence G)ᵀ * incidence G) e e = 2 := by
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, incidenceEntry] using hdiag
    rw [hdiag', Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq]
    norm_num [lineMatrix, SimpleGraph.adjMatrix_apply]
  · rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne heq, smul_zero, add_zero]
    change _ = (G.lineGraph.adjMatrix ℝ) e f
    rw [SimpleGraph.adjMatrix_apply, Matrix.mul_apply]
    by_cases h : G.lineGraph.Adj e f
    · obtain ⟨_, v, hve, hvf⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp h
      rw [if_pos h, Finset.sum_eq_single v]
      · simp [incidence, hve, hvf]
      · intro w _ hwv
        by_cases hwe : w ∈ e.val
        · have hwf : w ∉ f.val := fun hwf =>
            heq (Subtype.ext (Sym2.eq_of_ne_mem hwv hwe hve hwf hvf))
          simp [incidence, hwe, hwf]
        · simp [incidence, hwe]
      · simp
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro v _
      by_cases hve : v ∈ e.val
      · have hvf : v ∉ f.val := fun hvf => h
          (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨heq, v, hve, hvf⟩)
        simp [incidence, hve, hvf]
      · simp [incidence, hve]

private noncomputable def componentEquiv {V : Type} (G : SimpleGraph V) :
    (totalGraph G).ConnectedComponent ≃ G.ConnectedComponent := by
  classical
  have existsVertex (e : G.edgeSet) : ∃ v : V, v ∈ e.val := by
    let prove (s : Sym2 V) : ∃ v : V, v ∈ s := by
      induction s using Sym2.ind with
      | h a b => exact ⟨a, Sym2.mem_iff.mpr (Or.inl rfl)⟩
    exact prove e.val
  choose endpoint hendpoint using existsVertex
  have sameComponent (e : G.edgeSet) (v : V) (hv : v ∈ e.val) :
      G.connectedComponentMk v = G.connectedComponentMk (endpoint e) := by
    by_cases he : v = endpoint e
    · rw [he]
    · have hs := (Sym2.mem_and_mem_iff he).mp ⟨hv, hendpoint e⟩
      have hedge := e.property
      rw [hs] at hedge
      exact SimpleGraph.ConnectedComponent.sound ((G.mem_edgeSet.mp hedge).reachable)
  let label : V ⊕ G.edgeSet → G.ConnectedComponent :=
    Sum.elim G.connectedComponentMk (G.connectedComponentMk ∘ endpoint)
  have hadj (a b : V ⊕ G.edgeSet) (h : (totalGraph G).Adj a b) : label a = label b := by
    cases a with
    | inl v =>
      cases b with
      | inl w => exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable h)
      | inr e => exact sameComponent e v h
    | inr e =>
      cases b with
      | inl v => exact (sameComponent e v h).symm
      | inr f =>
        obtain ⟨_, v, hve, hvf⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp h
        exact (sameComponent e v hve).symm.trans (sameComponent f v hvf)
  let fromTotal : (totalGraph G).ConnectedComponent → G.ConnectedComponent :=
    Quot.lift label (by
      rintro a b ⟨w⟩
      induction w with
      | nil => rfl
      | cons h _ ih => exact (hadj _ _ h).trans ih)
  let toTotal : G.ConnectedComponent → (totalGraph G).ConnectedComponent :=
    Quot.lift (fun v => (totalGraph G).connectedComponentMk (Sum.inl v)) (by
      rintro v w ⟨p⟩
      induction p with
      | nil => rfl
      | cons h _ ih =>
        exact (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable
          (show (totalGraph G).Adj (Sum.inl _) (Sum.inl _) from h))).trans ih)
  refine ⟨fromTotal, toTotal, ?_, ?_⟩
  · apply SimpleGraph.ConnectedComponent.ind
    intro a
    cases a with
    | inl v => rfl
    | inr e =>
      exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable
        (show (totalGraph G).Adj (Sum.inl (endpoint e)) (Sum.inr e) from hendpoint e))
  · apply SimpleGraph.ConnectedComponent.ind
    intro v
    rfl

private theorem lapRankNullity {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).rank + Fintype.card G.ConnectedComponent = Fintype.card V := by
  rw [G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix, Matrix.rank,
    ← Matrix.toLin'_apply', LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi]

theorem OMA.solution : type_of% @OMA.S_mo_327769.main := by
  intro V _ _ G _ _
  classical
  have hcol := incidenceColumns G
  refine ⟨incidenceRows G, hcol, ?_, ?_⟩
  · rw [hcol, add_sub_cancel_right]
    ext a b
    simp only [totalMatrix, SimpleGraph.adjMatrix_apply]
    cases a <;> cases b <;>
      simp [totalGraph, totalAdj, SimpleGraph.adjMatrix_apply, incidence, lineMatrix] <;>
      split_ifs <;> simp_all
  · have h₁ := lapRankNullity G
    have h₂ := lapRankNullity (totalGraph G)
    have hcard := Fintype.card_congr (componentEquiv G)
    rw [hcard, Fintype.card_sum] at h₂
    have hmatrix : totalLaplacian G = (totalGraph G).lapMatrix ℝ := by
      unfold totalLaplacian
      congr 1 <;> exact Subsingleton.elim _ _
    rw [hmatrix]
    omega
