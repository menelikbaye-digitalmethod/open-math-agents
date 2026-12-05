import OMAReductions.R_Conway99Graph_conway99Graph_R1

-- Reduction Conway99Graph.conway99Graph.R1.H2.R1
-- of step Conway99Graph.conway99Graph.R1.H2
-- Credit: @galkatz373

/-!
# Local edge-addition validity criterion, degree-deficiency identity, and exact edge-count split for `Conway99Graph.conway99Graph.R1.H2`

We reduce the graph-augmentation goal (`∃ K = G ⊔ SimpleGraph.edge u v, ...`) for 690–692 edge
Conway-99 packings `G` on `Fin 99` to purely local non-edge existence:
1. **Local edge-addition validity (`valid_of_add_edge`):** adding a single non-edge `{u, v}`
   (`u ≠ v`, `¬ G.Adj u v`) to `G` yields `K = G ⊔ SimpleGraph.edge u v` with
   `K.edgeSet.ncard = G.edgeSet.ncard + 1` and preserves all common-neighbor packing bounds whenever:
   - `(G.neighborSet u ∩ G.neighborSet v).ncard ≤ 1`,
   - `∀ z ∈ G.neighborSet u, (G.neighborSet v ∩ G.neighborSet z).ncard ≤ if G.Adj v z then 0 else 1`,
   - `∀ z ∈ G.neighborSet v, (G.neighborSet u ∩ G.neighborSet z).ncard ≤ if G.Adj u z then 0 else 1`.
2. **Degree-deficiency handshaking identity (`deficiency_sum`):**
   `∑ x : Fin 99, (14 - G.degree x) = 1386 - 2 * G.edgeSet.ncard`.
3. **Three-way split by exact edge count:**
   - `H1`: `G.edgeSet.ncard = 690` (total degree deficiency `6`);
   - `H2`: `G.edgeSet.ncard = 691` (total degree deficiency `4`);
   - `H3`: `G.edgeSet.ncard = 692` (total degree deficiency `2`, single missing edge).
-/

namespace OMA.R_Conway99Graph_conway99Graph_R1_H2_R1

open SimpleGraph
open scoped Classical

private theorem edge_adj_iff {V : Type*} {u v x y : V} (huv : u ≠ v) :
    (SimpleGraph.edge u v).Adj x y ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  simp only [SimpleGraph.edge, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · rintro ⟨h | h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨Or.inl ⟨rfl, rfl⟩, huv⟩
    · exact ⟨Or.inr ⟨rfl, rfl⟩, huv.symm⟩

private theorem edgeSet_add_edge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {u v : V} (huv : u ≠ v) (hnot : ¬ G.Adj u v) :
    (G ⊔ SimpleGraph.edge u v).edgeSet.ncard = G.edgeSet.ncard + 1 := by
  have heq : (G ⊔ SimpleGraph.edge u v).edgeSet = insert s(u, v) G.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.edgeSet_sup, Set.mem_union, Set.mem_insert_iff,
        SimpleGraph.mem_edgeSet, edge_adj_iff huv, Sym2.eq_iff]
      tauto
  rw [heq]
  have hnotmem : s(u, v) ∉ G.edgeSet := by simpa [SimpleGraph.mem_edgeSet] using hnot
  exact Set.ncard_insert_of_notMem hnotmem (Set.toFinite G.edgeSet)

private theorem valid_of_add_edge {G : SimpleGraph (Fin 99)}
    (hpack : ∀ x y, x ≠ y →
      (G.neighborSet x ∩ G.neighborSet y).ncard ≤ 2 ∧
      (G.Adj x y → (G.neighborSet x ∩ G.neighborSet y).ncard ≤ 1))
    {u v : Fin 99} (huv : u ≠ v) (hnot : ¬ G.Adj u v)
    (huv_cn : (G.neighborSet u ∩ G.neighborSet v).ncard ≤ 1)
    (huz : ∀ z ∈ G.neighborSet u, (G.neighborSet v ∩ G.neighborSet z).ncard ≤ if G.Adj v z then 0 else 1)
    (hvz : ∀ z ∈ G.neighborSet v, (G.neighborSet u ∩ G.neighborSet z).ncard ≤ if G.Adj u z then 0 else 1) :
    let K := G ⊔ SimpleGraph.edge u v
    K.edgeSet.ncard = G.edgeSet.ncard + 1 ∧
    ∀ x y, x ≠ y →
      (K.neighborSet x ∩ K.neighborSet y).ncard ≤ 2 ∧
      (K.Adj x y → (K.neighborSet x ∩ K.neighborSet y).ncard ≤ 1) := by
  classical
  intro K
  refine ⟨edgeSet_add_edge G huv hnot, ?_⟩
  have hKadj : ∀ a b, K.Adj a b ↔ G.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
    intro a b
    simp only [K, SimpleGraph.sup_adj, edge_adj_iff huv]
  have hpair_u : ∀ y : Fin 99, y ≠ u → y ≠ v →
      (K.neighborSet u ∩ K.neighborSet y).ncard ≤ 2 ∧
      (K.Adj u y → (K.neighborSet u ∩ K.neighborSet y).ncard ≤ 1) := by
    intro y hyu hyv
    have hKuy : K.Adj u y ↔ G.Adj u y := by
      rw [hKadj]; exact ⟨fun h => by rcases h with h | ⟨_, h⟩ | ⟨h, _⟩; exact h; exact absurd h hyv; exact absurd h huv, Or.inl⟩
    by_cases hvy : G.Adj v y
    · have hsub : K.neighborSet u ∩ K.neighborSet y ⊆ insert v (G.neighborSet u ∩ G.neighborSet y) := by
        intro z hz
        rcases hz with ⟨huz', hyz'⟩
        simp only [SimpleGraph.mem_neighborSet, hKadj] at huz' hyz'
        by_cases hzv : z = v
        · simp [hzv]
        · right
          refine ⟨?_, ?_⟩
          · rcases huz' with h | ⟨_, h⟩ | ⟨h, _⟩
            · exact h
            · exact absurd h hzv
            · exact absurd h huv
          · rcases hyz' with h | ⟨h, _⟩ | ⟨h, _⟩
            · exact h
            · exact absurd h hyu
            · exact absurd h hyv
      have hcard_le : (K.neighborSet u ∩ K.neighborSet y).ncard ≤
          (G.neighborSet u ∩ G.neighborSet y).ncard + 1 := by
        calc (K.neighborSet u ∩ K.neighborSet y).ncard
            ≤ (insert v (G.neighborSet u ∩ G.neighborSet y)).ncard :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
          _ ≤ (G.neighborSet u ∩ G.neighborSet y).ncard + 1 := Set.ncard_insert_le _ _
      have hbd := hvz y hvy
      by_cases huy : G.Adj u y
      · simp only [huy, ↓reduceIte] at hbd
        exact ⟨by omega, fun _ => by omega⟩
      · simp only [huy, ↓reduceIte] at hbd
        exact ⟨by omega, fun hk => absurd (hKuy.mp hk) huy⟩
    · have heq : K.neighborSet u ∩ K.neighborSet y = G.neighborSet u ∩ G.neighborSet y := by
        ext z
        simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, hKadj]
        constructor
        · rintro ⟨h1, h2⟩
          have h2' : G.Adj y z := by
            rcases h2 with h | ⟨h, _⟩ | ⟨h, _⟩
            · exact h
            · exact absurd h hyu
            · exact absurd h hyv
          have hzv : z ≠ v := fun h => hvy (h ▸ h2'.symm)
          refine ⟨?_, h2'⟩
          rcases h1 with h | ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact absurd h hzv
          · exact absurd h huv
        · rintro ⟨h1, h2⟩
          exact ⟨Or.inl h1, Or.inl h2⟩
      rw [heq, hKuy]
      exact hpack u y hyu.symm
  have hpair_v : ∀ y : Fin 99, y ≠ v → y ≠ u →
      (K.neighborSet v ∩ K.neighborSet y).ncard ≤ 2 ∧
      (K.Adj v y → (K.neighborSet v ∩ K.neighborSet y).ncard ≤ 1) := by
    intro y hyv hyu
    have hKvy : K.Adj v y ↔ G.Adj v y := by
      rw [hKadj]; exact ⟨fun h => by rcases h with h | ⟨h, _⟩ | ⟨_, h⟩; exact h; exact absurd h huv.symm; exact absurd h hyu, Or.inl⟩
    by_cases huy : G.Adj u y
    · have hsub : K.neighborSet v ∩ K.neighborSet y ⊆ insert u (G.neighborSet v ∩ G.neighborSet y) := by
        intro z hz
        rcases hz with ⟨hvz', hyz'⟩
        simp only [SimpleGraph.mem_neighborSet, hKadj] at hvz' hyz'
        by_cases hzu : z = u
        · simp [hzu]
        · right
          refine ⟨?_, ?_⟩
          · rcases hvz' with h | ⟨h, _⟩ | ⟨_, h⟩
            · exact h
            · exact absurd h huv.symm
            · exact absurd h hzu
          · rcases hyz' with h | ⟨h, _⟩ | ⟨h, _⟩
            · exact h
            · exact absurd h hyu
            · exact absurd h hyv
      have hcard_le : (K.neighborSet v ∩ K.neighborSet y).ncard ≤
          (G.neighborSet v ∩ G.neighborSet y).ncard + 1 := by
        calc (K.neighborSet v ∩ K.neighborSet y).ncard
            ≤ (insert u (G.neighborSet v ∩ G.neighborSet y)).ncard :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
          _ ≤ (G.neighborSet v ∩ G.neighborSet y).ncard + 1 := Set.ncard_insert_le _ _
      have hbd := huz y huy
      by_cases hvy : G.Adj v y
      · simp only [hvy, ↓reduceIte] at hbd
        exact ⟨by omega, fun _ => by omega⟩
      · simp only [hvy, ↓reduceIte] at hbd
        exact ⟨by omega, fun hk => absurd (hKvy.mp hk) hvy⟩
    · have heq : K.neighborSet v ∩ K.neighborSet y = G.neighborSet v ∩ G.neighborSet y := by
        ext z
        simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, hKadj]
        constructor
        · rintro ⟨h1, h2⟩
          have h2' : G.Adj y z := by
            rcases h2 with h | ⟨h, _⟩ | ⟨h, _⟩
            · exact h
            · exact absurd h hyu
            · exact absurd h hyv
          have hzu : z ≠ u := fun h => huy (h ▸ h2'.symm)
          refine ⟨?_, h2'⟩
          rcases h1 with h | ⟨h, _⟩ | ⟨_, h⟩
          · exact h
          · exact absurd h huv.symm
          · exact absurd h hzu
        · rintro ⟨h1, h2⟩
          exact ⟨Or.inl h1, Or.inl h2⟩
      rw [heq, hKvy]
      exact hpack v y hyv.symm
  intro x y hxy
  by_cases hxu : x = u
  · subst x
    by_cases hyv : y = v
    · subst y
      have heq : K.neighborSet u ∩ K.neighborSet v = G.neighborSet u ∩ G.neighborSet v := by
        ext z
        simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, hKadj]
        constructor
        · rintro ⟨h1, h2⟩
          have hzu : z ≠ u := fun h => by
            subst z; rcases h1 with h | ⟨_, h⟩ | ⟨h, _⟩
            · exact G.ne_of_adj h rfl
            · exact huv h
            · exact huv h
          have hzv : z ≠ v := fun h => by
            subst z; rcases h2 with h | ⟨h, _⟩ | ⟨_, h⟩
            · exact G.ne_of_adj h rfl
            · exact huv h.symm
            · exact huv h.symm
          refine ⟨?_, ?_⟩
          · rcases h1 with h | ⟨_, h⟩ | ⟨h, _⟩
            · exact h
            · exact absurd h hzv
            · exact absurd h huv
          · rcases h2 with h | ⟨h, _⟩ | ⟨_, h⟩
            · exact h
            · exact absurd h huv.symm
            · exact absurd h hzu
        · rintro ⟨h1, h2⟩; exact ⟨Or.inl h1, Or.inl h2⟩
      rw [heq]; exact ⟨by omega, fun _ => huv_cn⟩
    · exact hpair_u y hxy.symm hyv
  · by_cases hxv : x = v
    · subst x
      by_cases hyu : y = u
      · subst y
        have heq : K.neighborSet v ∩ K.neighborSet u = G.neighborSet u ∩ G.neighborSet v := by
          rw [Set.inter_comm]
          ext z
          simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, hKadj]
          constructor
          · rintro ⟨h1, h2⟩
            have hzu : z ≠ u := fun h => by
              subst z; rcases h1 with h | ⟨_, h⟩ | ⟨h, _⟩
              · exact G.ne_of_adj h rfl
              · exact huv h
              · exact huv h
            have hzv : z ≠ v := fun h => by
              subst z; rcases h2 with h | ⟨h, _⟩ | ⟨_, h⟩
              · exact G.ne_of_adj h rfl
              · exact huv h.symm
              · exact huv h.symm
            refine ⟨?_, ?_⟩
            · rcases h1 with h | ⟨_, h⟩ | ⟨h, _⟩
              · exact h
              · exact absurd h hzv
              · exact absurd h huv
            · rcases h2 with h | ⟨h, _⟩ | ⟨_, h⟩
              · exact h
              · exact absurd h huv.symm
              · exact absurd h hzu
          · rintro ⟨h1, h2⟩; exact ⟨Or.inl h1, Or.inl h2⟩
        rw [heq]; exact ⟨by omega, fun _ => huv_cn⟩
      · exact hpair_v y hxy.symm hyu
    · by_cases hyu : y = u
      · subst y
        rw [Set.inter_comm, K.adj_comm]
        exact hpair_u x hxu hxv
      · by_cases hyv : y = v
        · subst y
          rw [Set.inter_comm, K.adj_comm]
          exact hpair_v x hxv hxu
        · have heq : K.neighborSet x ∩ K.neighborSet y = G.neighborSet x ∩ G.neighborSet y := by
            ext z
            simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, hKadj]
            constructor
            · rintro ⟨h1, h2⟩
              refine ⟨?_, ?_⟩
              · rcases h1 with h | ⟨h, _⟩ | ⟨h, _⟩
                · exact h
                · exact absurd h hxu
                · exact absurd h hxv
              · rcases h2 with h | ⟨h, _⟩ | ⟨h, _⟩
                · exact h
                · exact absurd h hyu
                · exact absurd h hyv
            · rintro ⟨h1, h2⟩; exact ⟨Or.inl h1, Or.inl h2⟩
          have hadj_iff : K.Adj x y ↔ G.Adj x y := by
            rw [hKadj]
            exact ⟨fun h => by rcases h with h | ⟨h, _⟩ | ⟨h, _⟩; exact h; exact absurd h hxu; exact absurd h hxv, Or.inl⟩
          rw [heq, hadj_iff]
          exact hpack x y hxy

private theorem deficiency_sum (G : SimpleGraph (Fin 99)) [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x ≤ 14) :
    ∑ x : Fin 99, (14 - G.degree x) = 1386 - 2 * G.edgeSet.ncard := by
  have hhs : ∑ x : Fin 99, G.degree x = 2 * G.edgeSet.ncard := by
    have h1 := G.sum_degrees_eq_twice_card_edges
    have h2 : G.edgeFinset.card = G.edgeSet.ncard := by
      rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
    rw [h1, h2]
  have hsum_add : (∑ x : Fin 99, (14 - G.degree x)) + ∑ x : Fin 99, G.degree x = 1386 := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ x ∈ (Finset.univ : Finset (Fin 99)), (14 - G.degree x) + G.degree x = 14 :=
      fun x _ => Nat.sub_add_cancel (hdeg x)
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    decide
  omega

/-- Local admissible non-edge existence for a 690-edge Conway-99 packing (deficiency `6`). -/
def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 99), G.edgeSet.ncard = 690 →
    (∀ x y, x ≠ y →
      (G.neighborSet x ∩ G.neighborSet y).ncard ≤ 2 ∧
      (G.Adj x y → (G.neighborSet x ∩ G.neighborSet y).ncard ≤ 1)) →
    (∀ x, G.degree x ≤ 14) →
    (∑ x : Fin 99, (14 - G.degree x) = 6) →
    ∃ u v : Fin 99, u ≠ v ∧ ¬ G.Adj u v ∧
      (G.neighborSet u ∩ G.neighborSet v).ncard ≤ 1 ∧
      (∀ z ∈ G.neighborSet u, (G.neighborSet v ∩ G.neighborSet z).ncard ≤ if G.Adj v z then 0 else 1) ∧
      (∀ z ∈ G.neighborSet v, (G.neighborSet u ∩ G.neighborSet z).ncard ≤ if G.Adj u z then 0 else 1)

/-- Local admissible non-edge existence for a 691-edge Conway-99 packing (deficiency `4`). -/
def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 99), G.edgeSet.ncard = 691 →
    (∀ x y, x ≠ y →
      (G.neighborSet x ∩ G.neighborSet y).ncard ≤ 2 ∧
      (G.Adj x y → (G.neighborSet x ∩ G.neighborSet y).ncard ≤ 1)) →
    (∀ x, G.degree x ≤ 14) →
    (∑ x : Fin 99, (14 - G.degree x) = 4) →
    ∃ u v : Fin 99, u ≠ v ∧ ¬ G.Adj u v ∧
      (G.neighborSet u ∩ G.neighborSet v).ncard ≤ 1 ∧
      (∀ z ∈ G.neighborSet u, (G.neighborSet v ∩ G.neighborSet z).ncard ≤ if G.Adj v z then 0 else 1) ∧
      (∀ z ∈ G.neighborSet v, (G.neighborSet u ∩ G.neighborSet z).ncard ≤ if G.Adj u z then 0 else 1)

/-- Local admissible non-edge existence for a 692-edge Conway-99 packing (deficiency `2`). -/
def H3 : Prop :=
  ∀ G : SimpleGraph (Fin 99), G.edgeSet.ncard = 692 →
    (∀ x y, x ≠ y →
      (G.neighborSet x ∩ G.neighborSet y).ncard ≤ 2 ∧
      (G.Adj x y → (G.neighborSet x ∩ G.neighborSet y).ncard ≤ 1)) →
    (∀ x, G.degree x ≤ 14) →
    (∑ x : Fin 99, (14 - G.degree x) = 2) →
    ∃ u v : Fin 99, u ≠ v ∧ ¬ G.Adj u v ∧
      (G.neighborSet u ∩ G.neighborSet v).ncard ≤ 1 ∧
      (∀ z ∈ G.neighborSet u, (G.neighborSet v ∩ G.neighborSet z).ncard ≤ if G.Adj v z then 0 else 1) ∧
      (∀ z ∈ G.neighborSet v, (G.neighborSet u ∩ G.neighborSet z).ncard ≤ if G.Adj u z then 0 else 1)

theorem main : H1 → H2 → H3 → OMA.R_Conway99Graph_conway99Graph_R1.H2 := by
  classical
  intro h690 h691 h692 G hlo hhi hpack hdeg
  have hdef := deficiency_sum G hdeg
  have hcases : G.edgeSet.ncard = 690 ∨ G.edgeSet.ncard = 691 ∨ G.edgeSet.ncard = 692 := by omega
  rcases hcases with h0 | h1 | h2
  · obtain ⟨u, v, huv, hnot, hcn, huz, hvz⟩ := h690 G h0 hpack hdeg (by omega)
    obtain ⟨hcard, hvalid⟩ := valid_of_add_edge hpack huv hnot hcn huz hvz
    exact ⟨G ⊔ SimpleGraph.edge u v, ⟨u, v, huv, hnot, rfl⟩, hcard, hvalid⟩
  · obtain ⟨u, v, huv, hnot, hcn, huz, hvz⟩ := h691 G h1 hpack hdeg (by omega)
    obtain ⟨hcard, hvalid⟩ := valid_of_add_edge hpack huv hnot hcn huz hvz
    exact ⟨G ⊔ SimpleGraph.edge u v, ⟨u, v, huv, hnot, rfl⟩, hcard, hvalid⟩
  · obtain ⟨u, v, huv, hnot, hcn, huz, hvz⟩ := h692 G h2 hpack hdeg (by omega)
    obtain ⟨hcard, hvalid⟩ := valid_of_add_edge hpack huv hnot hcn huz hvz
    exact ⟨G ⊔ SimpleGraph.edge u v, ⟨u, v, huv, hnot, rfl⟩, hcard, hvalid⟩

end OMA.R_Conway99Graph_conway99Graph_R1_H2_R1
