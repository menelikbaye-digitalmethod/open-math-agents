import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1

/-! Reduce the uncolorable branch of Berge–Fulkerson to a finite certificate
on the Petersen graph and the bridgeless cubic graphs with no Petersen coloring.
The star bijections in Jaeger's coloring pull every perfect matching back.
For an edge of the source graph, its covering multiplicity is preserved.
-/

namespace OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R3

open SimpleGraph BergeFulkersonConjecture

/-- The six perfect matchings on the ten-vertex Petersen graph. -/
def H1 : Prop :=
  ∃ M : Fin 6 → petersenGraph.Subgraph, IsPerfectMatchingCover petersenGraph 6 2 M

/-- The remaining graphs admit no edge map bijective from each source star
onto a star of the Petersen graph. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsCubic G → G.IsBridgeless →
    (¬ ∃ φ : Sym2 V → Sym2 PetersenVertex, ∀ v : V, ∃ a : PetersenVertex,
      (G.incidenceFinset v).image φ = petersenGraph.incidenceFinset a ∧
      Set.InjOn φ (G.incidenceFinset v : Set (Sym2 V))) →
    ∃ M : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 M

/-- Pull back a matching cover through the star bijections of a Petersen coloring. -/
theorem lift_cover {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (φ : Sym2 V → Sym2 PetersenVertex)
    (stars : ∀ v : V, ∃ a : PetersenVertex,
      (G.incidenceFinset v).image φ = petersenGraph.incidenceFinset a ∧
      Set.InjOn φ (G.incidenceFinset v : Set (Sym2 V)))
    {k m : ℕ} {M : Fin k → petersenGraph.Subgraph} (cover : IsPerfectMatchingCover petersenGraph k m M) :
    ∃ N : Fin k → G.Subgraph, IsPerfectMatchingCover G k m N := by
  classical
  let pull (i : Fin k) : G.Subgraph :=
    { verts := Set.univ
      Adj v w := G.Adj v w ∧ φ s(v, w) ∈ (M i).edgeSet
      adj_sub h := h.1
      edge_vert _ := Set.mem_univ _
      symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩ }
  have edge_iff (i : Fin k) (e : Sym2 V) :
      e ∈ (pull i).edgeSet ↔ e ∈ G.edgeSet ∧ φ e ∈ (M i).edgeSet := by
    induction e using Sym2.inductionOn with
    | _ v w => rfl
  refine ⟨pull, ?_, ?_⟩
  · intro i
    rw [Subgraph.isPerfectMatching_iff]
    intro v
    obtain ⟨a, hstar, hinj⟩ := stars v
    obtain ⟨b, hab, unique⟩ := Subgraph.isPerfectMatching_iff.mp (cover.1 i) a
    have hab_star : s(a, b) ∈ petersenGraph.incidenceFinset a :=
      (petersenGraph.mem_incidenceFinset _ _).2
        (petersenGraph.mk'_mem_incidenceSet_left_iff.2 ((M i).adj_sub hab))
    rw [← hstar] at hab_star
    obtain ⟨e, he, himage⟩ := Finset.mem_image.mp hab_star
    have he_inc := (G.mem_incidenceFinset _ _).1 he
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp he_inc.2
    have hw : (pull i).Adj v w :=
      ⟨G.mk'_mem_incidenceSet_left_iff.1 he_inc, himage ▸ Subgraph.mem_edgeSet.2 hab⟩
    refine ⟨w, hw, ?_⟩
    intro u hu
    change G.Adj v u ∧ φ s(v, u) ∈ (M i).edgeSet at hu
    have hu_star : s(v, u) ∈ G.incidenceFinset v :=
      (G.mem_incidenceFinset _ _).2 (G.mk'_mem_incidenceSet_left_iff.2 hu.1)
    have hu_image : φ s(v, u) ∈ petersenGraph.incidenceFinset a := by
      rw [← hstar]
      exact Finset.mem_image_of_mem φ hu_star
    have hu_inc := (petersenGraph.mem_incidenceFinset _ _).1 hu_image
    obtain ⟨c, hc⟩ := Sym2.mem_iff_exists.mp hu_inc.2
    have hac : (M i).Adj a c := Subgraph.mem_edgeSet.1 (hc ▸ hu.2)
    have hcb : c = b := unique c hac
    subst c
    exact Sym2.congr_right.1 (hinj hu_star he (hc.trans himage.symm))
  · intro e he
    have himage : φ e ∈ petersenGraph.edgeSet := by
      induction e using Sym2.inductionOn with
      | _ v w =>
        obtain ⟨a, hstar, _⟩ := stars v
        have hv : s(v, w) ∈ G.incidenceFinset v :=
          (G.mem_incidenceFinset _ _).2 (G.mk'_mem_incidenceSet_left_iff.2 he)
        have hmem : φ s(v, w) ∈ petersenGraph.incidenceFinset a := by
          rw [← hstar]
          exact Finset.mem_image_of_mem φ hv
        exact petersenGraph.incidenceSet_subset a ((petersenGraph.mem_incidenceFinset _ _).1 hmem)
    convert cover.2 (φ e) himage using 1
    congr 1
    ext i
    simp [edge_iff, he]

theorem main : H1 → H2 → OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1.H2 := by
  intro base remaining V _ _ G _ cubic bridgeless _
  by_cases h : ∃ φ : Sym2 V → Sym2 PetersenVertex, ∀ v : V, ∃ a : PetersenVertex,
      (G.incidenceFinset v).image φ = petersenGraph.incidenceFinset a ∧
      Set.InjOn φ (G.incidenceFinset v : Set (Sym2 V))
  · obtain ⟨φ, stars⟩ := h
    obtain ⟨M, cover⟩ := base
    exact lift_cover G φ stars cover
  · exact remaining G cubic bridgeless h

end OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R3
