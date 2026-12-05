import OMAStatements.S_oeis_a095338

open Finset SimpleGraph OMA.S_oeis_a095338

-- A graph on V is a subset of the unordered pairs of distinct vertices.
private lemma graphCount (V : Type) [Fintype V] [DecidableEq V] :
    Fintype.card (SimpleGraph V) = 2 ^ (Fintype.card V).choose 2 := by
  classical
  let e : SimpleGraph V ≃ Set {p : Sym2 V // ¬ p.IsDiag} :=
    { toFun := fun G => Subtype.val ⁻¹' G.edgeSet
      invFun := fun S => fromEdgeSet (Subtype.val '' S)
      left_inv := fun G => edgeSet_injective (by
        ext p
        simp only [edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_image, Set.mem_preimage,
          Sym2.mem_diagSet]
        constructor
        · rintro ⟨⟨q, hq, rfl⟩, _⟩
          exact hq
        · exact fun hp => ⟨⟨⟨p, G.not_isDiag_of_mem_edgeSet hp⟩, hp, rfl⟩,
            G.not_isDiag_of_mem_edgeSet hp⟩)
      right_inv := fun S => by
        ext p
        rw [Set.mem_preimage, edgeSet_fromEdgeSet]
        simp [Set.mem_sdiff, Subtype.val_injective.mem_set_image, p.property] }
  rw [Fintype.card_congr e, Fintype.card_set, Sym2.card_subtype_not_diag]

-- Attach the root to its one neighbor in an arbitrary graph on the other vertices.
open Classical in
private lemma countAt {n : ℕ} (v : Fin n) :
    (univ.filter fun G : SimpleGraph (Fin n) => G.degree v = 1).card =
      (n - 1) * 2 ^ (n - 1).choose 2 := by
  classical
  let V := {w : Fin n // w ≠ v}
  let e : V ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
  let attach (p : V × SimpleGraph V) := edge v p.1.val ⊔ p.2.map e
  have root (p : V × SimpleGraph V) (w : Fin n) : (attach p).Adj v w ↔ w = p.1.val := by
    have hv : v ≠ p.1.val := p.1.property.symm
    have hnot : ¬ (p.2.map e).Adj v w := by
      rw [map_adj e]
      rintro ⟨a, b, _, ha, _⟩
      exact a.property ha
    simp only [attach, sup_adj, hnot, or_false, edge_adj, eq_self, true_and, hv, false_and]
    refine ⟨And.left, ?_⟩
    rintro rfl
    exact ⟨rfl, hv⟩
  have away (p : V × SimpleGraph V) (a b : V) :
      (attach p).Adj a.val b.val ↔ p.2.Adj a b := by
    change (edge v p.1.val ⊔ p.2.map e).Adj (e a) (e b) ↔ _
    rw [sup_adj, map_adj_apply, edge_adj]
    simp [e, a.property, b.property]
  have hV : Fintype.card V = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  rw [← hV, ← graphCount V, ← Fintype.card_prod, ← card_univ]
  symm
  refine card_bij (fun p _ => attach p) ?_ ?_ ?_
  · intro p _
    have degreeOne (G : SimpleGraph (Fin n)) (h : ∃! w, G.Adj v w) : G.degree v = 1 :=
      degree_eq_one_iff_existsUnique_adj.mpr h
    exact mem_filter.mpr ⟨mem_univ _, degreeOne (attach p)
      ⟨p.1.val, (root p _).mpr rfl, fun w hw => (root p w).mp hw⟩⟩
  · intro p _ q _ h
    refine Prod.ext (Subtype.ext ((root q p.1.val).mp (h ▸ (root p _).mpr rfl))) ?_
    ext a b
    rw [← away p, ← away q, h]
  · intro G hg
    obtain ⟨u, hu, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp (mem_filter.mp hg).2
    let p : V × SimpleGraph V := (⟨u, hu.ne.symm⟩, G.comap e)
    refine ⟨p, mem_univ _, ?_⟩
    have hroot (w : Fin n) : G.Adj v w ↔ w = u :=
      ⟨huniq w, fun h => h.symm ▸ hu⟩
    ext a b
    by_cases ha : a = v
    · subst a
      exact (root p b).trans (hroot b).symm
    by_cases hb : b = v
    · subst b
      rw [adj_comm (G := attach p) a v, root p, adj_comm (G := G) a v, hroot]
    exact away p ⟨a, ha⟩ ⟨b, hb⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a095338.main := by
  classical
  intro n _
  simp only [a, leaves, card_filter]
  rw [sum_comm]
  simp only [← card_filter]
  simp only [countAt, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring
