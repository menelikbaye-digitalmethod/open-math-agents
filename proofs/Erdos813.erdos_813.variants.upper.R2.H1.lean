import OMAReductions.R_Erdos813_erdos_813_variants_upper_R2

-- Step Erdos813.erdos_813.variants.upper.R2.H1: hypothesis H1 of reduction Erdos813.erdos_813.variants.upper.R2
-- Credit: @palvimaki
-- H1 := let E : Finset (Fin 7 × Fin 7) :=
--        {(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (0, 4), (0, 5), (4, 5), (4, 6), (5, 6), (3, 6)}
--      let M : SimpleGraph (Fin 7) :=
--        { Adj := fun a b => a ≠ b ∧ ((a, b) ∈ E ∨ (b, a) ∈ E)
--          symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
--          loopless := ⟨fun _ h => h.1 rfl⟩ }
--      ∀ G : SimpleGraph (Fin 7),
--        (∀ s : Finset (Fin 7), s.card = 3 → ¬ G.IsIndepSet s) → G.CliqueFree 4 →
--        SimpleGraph.IsContained M G
--
-- Idea. This is Lemma 3.6 of Bucic and Sudakov (arXiv 2007.03667), where the spindle has the name H7.
-- Write `M` for the Moser spindle. Let `G` have 7 vertices, no independent 3-set and no 4-clique.
-- 1. The non-neighbours of a vertex are adjacent (`F`). Thus the non-neighbours form a clique, with at most 3
--    vertices. Each vertex has at least 3 neighbours (`three_le_degree`).
-- 2. Thus each degree is 3, 4 or 5. If no vertex has degree 4, each of the 7 degrees is odd, and their sum is odd.
--    But the sum of the degrees is twice the number of edges. So some vertex has 4 neighbours
--    (`exists_degree_four`).
-- 3. Two triangles with no common vertex exist (`two_triangles`). Case A: a vertex has 3 non-neighbours. They
--    make one triangle. An edge among its 3 neighbours makes the other triangle with the vertex. Case B: each vertex
--    has at most 2 non-neighbours. A vertex `v` of degree 4 has two non-neighbours `u` and `w`. They are adjacent,
--    and one vertex is adjacent to both. The other 3 neighbours of `v` contain an edge. So the triangles `u w t`
--    and `v x y` have no common vertex.
-- 4. The seventh vertex `r` is in neither triangle. It has 3 or 4 neighbours. At most 2 of them are in each triangle.
--    So the distribution is (2, 2), (2, 1) or (1, 2), and in each case the 7 vertices are in the position of the
--    spindle: a hub, two diamonds, and the edge between the two tips (`spindle_lemma`).

open scoped Classical

namespace OMA.Erdos813UpperSpindle

/-- The Moser spindle on `Fin 7`: hub `0`, two diamonds, tip edge `(3, 6)`. -/
def E : Finset (Fin 7 × Fin 7) :=
  {(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (0, 4), (0, 5), (4, 5), (4, 6), (5, 6), (3, 6)}

/-- The Moser spindle. -/
def M : SimpleGraph (Fin 7) :=
  { Adj := fun a b => a ≠ b ∧ ((a, b) ∈ E ∨ (b, a) ∈ E)
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }

/-- No independent set of 3 vertices. -/
abbrev NoInd (G : SimpleGraph (Fin 7)) : Prop :=
  ∀ s : Finset (Fin 7), s.card = 3 → ¬ G.IsIndepSet s

/-- No 4-clique. -/
abbrev NoK4 (G : SimpleGraph (Fin 7)) : Prop := G.CliqueFree 4

/-- The non-neighbours of `v`, without `v`. -/
noncomputable def NN (G : SimpleGraph (Fin 7)) (v : Fin 7) : Finset (Fin 7) :=
  (Finset.univ.erase v) \ G.neighborFinset v

/-- A triangle: three different vertices that are pairwise adjacent. -/
def Tri (G : SimpleGraph (Fin 7)) (x y z : Fin 7) : Prop :=
  x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ G.Adj x y ∧ G.Adj x z ∧ G.Adj y z

variable {G : SimpleGraph (Fin 7)}

/-- Seven listed vertices are different when the finset of them has 7 elements. -/
private theorem injective_of_card7 {V : Type*} [DecidableEq V] (u c₁ c₂ a₁ b₁ a₂ b₂ : V)
    (hcard : ({u, c₁, c₂, a₁, b₁, a₂, b₂} : Finset V).card = 7) :
    Function.Injective (![u, a₁, b₁, c₁, a₂, b₂, c₂] : Fin 7 → V) := by
  have him : (Finset.univ.image (![u, a₁, b₁, c₁, a₂, b₂, c₂] : Fin 7 → V)) =
      {u, c₁, c₂, a₁, b₁, a₂, b₂} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨6, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
  have hci : (Finset.univ.image (![u, a₁, b₁, c₁, a₂, b₂, c₂] : Fin 7 → V)).card =
      (Finset.univ : Finset (Fin 7)).card := by
    rw [him, hcard, Finset.card_univ, Fintype.card_fin]
  have hinj := Finset.card_image_iff.mp hci
  intro x y h
  exact hinj (Finset.mem_univ x) (Finset.mem_univ y) h

/-- The hub criterion: 7 different vertices in the position of the spindle give a copy of `M`.
`u` is the hub, `c₁ c₂` are the two tips (adjacent), `a₁ b₁` is the edge near `c₁`, and
`a₂ b₂` is the edge near `c₂`. -/
private theorem spindle_of_hub {V : Type*} {H : SimpleGraph V} (u c₁ c₂ a₁ b₁ a₂ b₂ : V)
    (hinj : Function.Injective (![u, a₁, b₁, c₁, a₂, b₂, c₂] : Fin 7 → V))
    (e01 : H.Adj u a₁) (e02 : H.Adj u b₁) (e12 : H.Adj a₁ b₁)
    (e13 : H.Adj a₁ c₁) (e23 : H.Adj b₁ c₁)
    (e04 : H.Adj u a₂) (e05 : H.Adj u b₂) (e45 : H.Adj a₂ b₂)
    (e46 : H.Adj a₂ c₂) (e56 : H.Adj b₂ c₂)
    (e36 : H.Adj c₁ c₂) :
    SimpleGraph.IsContained M H := by
  refine ⟨{ toHom := ⟨![u, a₁, b₁, c₁, a₂, b₂, c₂], ?_⟩, injective' := hinj }⟩
  intro x y hxy
  fin_cases x <;> fin_cases y <;> simp_all [M, E]
  all_goals solve_by_elim [SimpleGraph.adj_symm H]

section Helpers

private theorem inter_eq_right_of_subset {α : Type*} [DecidableEq α] {s t : Finset α}
    (h : t ⊆ s) : s ∩ t = t := by
  ext a
  simp only [Finset.mem_inter]
  exact ⟨fun h1 => h1.2, fun h2 => ⟨h h2, h2⟩⟩

/-- Adjacent vertices are different. -/
private theorem adj_ne {a b : Fin 7} (h : G.Adj a b) : a ≠ b := fun hab => by
  subst hab
  exact absurd h (by simp)

/-- No independent 3-set: three different vertices without edges are impossible. -/
private theorem ind3_false (hind : NoInd G) {x y z : Fin 7} (h1 : x ≠ y) (h2 : x ≠ z)
    (h3 : y ≠ z) (hxy : ¬ G.Adj x y) (hxz : ¬ G.Adj x z) (hyz : ¬ G.Adj y z) : False :=
  hind {x, y, z} (by simp [h1, h2, h3]) (by
    rw [SimpleGraph.isIndepSet_iff]
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first
      | assumption
      | simp
      | exact fun h => hxy h.symm
      | exact fun h => hxz h.symm
      | exact fun h => hyz h.symm)

/-- Fact F of the paper: the non-neighbours of each vertex are adjacent. -/
private theorem F (hind : NoInd G) {v a b : Fin 7} (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b)
    (h1 : ¬ G.Adj v a) (h2 : ¬ G.Adj v b) : G.Adj a b := by
  by_contra h3
  exact ind3_false hind hva hvb hab h1 h2 h3

/-- No 4-clique: four different vertices that are pairwise adjacent are impossible. -/
private theorem k4_false (hk4 : NoK4 G) {a b c d : Fin 7} (h1 : a ≠ b) (h2 : a ≠ c)
    (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d) (hab : G.Adj a b) (hac : G.Adj a c)
    (had : G.Adj a d) (hbc : G.Adj b c) (hbd : G.Adj b d) (hcd : G.Adj c d) : False := by
  refine hk4 {a, b, c, d} ⟨?_, by simp [h1, h2, h3, h4, h5, h6]⟩
  rw [SimpleGraph.isClique_iff]
  intro x hx y hy hxy
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  all_goals first
    | assumption
    | exact absurd rfl hxy
    | exact G.adj_symm (by assumption)

/-- A clique has at most 3 vertices. -/
private theorem clique_card_le_three (hk4 : NoK4 G) {s : Finset (Fin 7)} (hcl : G.IsClique s) :
    s.card ≤ 3 := by
  by_contra hlt
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (show 4 ≤ s.card by omega)
  exact hk4 t ⟨hcl.subset (Finset.coe_subset.mpr hts), htc⟩

private theorem mem_NN {v a : Fin 7} : a ∈ NN G v ↔ a ≠ v ∧ ¬ G.Adj v a := by
  simp only [NN, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, G.mem_neighborFinset,
    and_true]

/-- The non-neighbours of a vertex are a clique, with at most 3 vertices. -/
private theorem NN_clique (hind : NoInd G) (v : Fin 7) : G.IsClique (NN G v) := by
  rw [SimpleGraph.isClique_iff]
  intro a ha b hb hab
  exact F hind (mem_NN.mp ha).1.symm (mem_NN.mp hb).1.symm hab (mem_NN.mp ha).2 (mem_NN.mp hb).2

private theorem NN_card_le_three (hind : NoInd G) (hk4 : NoK4 G) (v : Fin 7) :
    (NN G v).card ≤ 3 :=
  clique_card_le_three hk4 (NN_clique hind v)

/-- A non-neighbour of `p` is different from each neighbour of `p`. -/
private theorem ne_NN_neighbor {p a b : Fin 7} (ha : a ∈ NN G p) (hb : b ∈ G.neighborFinset p) :
    a ≠ b := fun h => (mem_NN.mp ha).2 (h ▸ (G.mem_neighborFinset p b).mp hb)

/-- Neighbours and non-neighbours make the 6 other vertices. -/
private theorem card_NN_add_degree (v : Fin 7) : (NN G v).card + G.degree v = 6 := by
  have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := by
    intro a ha
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h
    subst h
    exact absurd ((G.mem_neighborFinset a a).mp ha) (by simp)
  have h1 := Finset.card_sdiff_add_card_inter (Finset.univ.erase v) (G.neighborFinset v)
  rw [inter_eq_right_of_subset hsub] at h1
  rw [NN, ← SimpleGraph.card_neighborFinset_eq_degree, h1]
  simp

/-- Each degree is at least 3. -/
private theorem three_le_degree (hind : NoInd G) (hk4 : NoK4 G) (v : Fin 7) : 3 ≤ G.degree v := by
  have h1 := card_NN_add_degree (G := G) v
  have h2 := NN_card_le_three hind hk4 v
  omega

/-- A triangle `t` and a vertex adjacent to all of `t` make a 4-clique. -/
private theorem k4_of_tri (hk4 : NoK4 G) {t : Finset (Fin 7)} {v : Fin 7} (ht : t.card = 3)
    (hcl : G.IsClique t) (hv : v ∉ t) (hall : ∀ x ∈ t, G.Adj v x) : False := by
  refine hk4 (insert v t) ⟨?_, by simp [hv, ht]⟩
  rw [SimpleGraph.isClique_iff] at hcl ⊢
  intro x hx y hy hxy
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact absurd rfl hxy
    · exact hall y hy'
  · rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact G.adj_symm (hall x hx')
    · exact hcl (Finset.mem_coe.mp hx') (Finset.mem_coe.mp hy') hxy

/-- No vertex is adjacent to all other vertices. -/
private theorem NN_nonempty (hind : NoInd G) (hk4 : NoK4 G) (v : Fin 7) : (NN G v).Nonempty := by
  by_contra h0
  have huniv : ∀ a : Fin 7, a ≠ v → G.Adj v a := by
    intro a ha
    by_contra hna
    exact h0 ⟨a, mem_NN.mpr ⟨ha, hna⟩⟩
  obtain ⟨u, hu⟩ : (Finset.univ.erase v).Nonempty := Finset.card_pos.mp (by simp)
  have hu1 : u ≠ v := (Finset.mem_erase.mp hu).1
  have huv : G.Adj u v := (huniv u hu1).symm
  -- `u` has at most 2 non-neighbours.
  have hcard2 : (NN G u).card ≤ 2 := by
    by_contra hlt
    obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (show 3 ≤ (NN G u).card by omega)
    have hvnot : v ∉ t := fun hm => (mem_NN.mp (hts hm)).2 huv
    have hcl : G.IsClique t := (NN_clique hind u).subset (Finset.coe_subset.mpr hts)
    exact k4_of_tri hk4 htc hcl hvnot (fun x hx => huniv x (fun h => hvnot (by rw [← h]; exact hx)))
  -- so `u` has at least 3 neighbours that are not `v`.
  have hsub2 : NN G u ⊆ (Finset.univ.erase v).erase u := by
    intro a ha
    rw [mem_NN] at ha
    refine Finset.mem_erase.mpr ⟨ha.1, Finset.mem_erase.mpr ⟨fun h => ha.2 (by rw [h]; exact huv),
      Finset.mem_univ _⟩⟩
  have hS : 3 ≤ ((Finset.univ.erase v).erase u \ NN G u).card := by
    have h1 := Finset.card_sdiff_add_card_inter ((Finset.univ.erase v).erase u) (NN G u)
    rw [inter_eq_right_of_subset hsub2] at h1
    have h2 : ((Finset.univ.erase v).erase u).card = 5 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu1, Finset.mem_univ u⟩),
        Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
      simp
    rw [h2] at h1
    omega
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq hS
  refine hind t htc ?_
  rw [SimpleGraph.isIndepSet_iff]
  intro x hx y hy hxy
  have hx' := Finset.mem_sdiff.mp (hts hx)
  have hy' := Finset.mem_sdiff.mp (hts hy)
  have hxu : x ≠ u := (Finset.mem_erase.mp hx'.1).1
  have hyu : y ≠ u := (Finset.mem_erase.mp hy'.1).1
  have hxv : x ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hx'.1).2).1
  have hyv : y ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hy'.1).2).1
  have hxadj : G.Adj u x := by
    by_contra hna
    exact hx'.2 (mem_NN.mpr ⟨hxu, hna⟩)
  have hyadj : G.Adj u y := by
    by_contra hna
    exact hy'.2 (mem_NN.mpr ⟨hyu, hna⟩)
  intro h
  exact k4_false hk4 hu1.symm hxv.symm hyv.symm hxu.symm hyu.symm hxy huv.symm (huniv x hxv)
    (huniv y hyv) hxadj hyadj h

/-- The sum of the degrees is even, and the 7 degrees are 3, 4 or 5, so some degree is 4. -/
private theorem exists_degree_four (hind : NoInd G) (hk4 : NoK4 G) : ∃ v : Fin 7, G.degree v = 4 := by
  by_contra h
  push Not at h
  have hmod : ∀ s : Finset (Fin 7), (∑ v ∈ s, G.degree v) % 2 = (∑ v ∈ s, G.degree v % 2) % 2 := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons]; omega
  have hdeg : ∀ v : Fin 7, G.degree v % 2 = 1 := by
    intro v
    have h3 := three_le_degree hind hk4 v
    have h5 : 0 < (NN G v).card := (NN_nonempty hind hk4 v).card_pos
    have h6 := card_NN_add_degree (G := G) v
    have h7 := h v
    omega
  have hsum : (∑ v : Fin 7, G.degree v % 2) = 7 := by simp [hdeg]
  have h1 := hmod Finset.univ
  rw [hsum] at h1
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges] at h1
  omega

/-- A triangle has an edge in each set of three different vertices without independent triple. -/
private theorem edge_of_not_indep (hind : NoInd G) {x y z : Fin 7} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) : G.Adj x y ∨ G.Adj x z ∨ G.Adj y z := by
  by_cases h1 : G.Adj x y
  · exact Or.inl h1
  by_cases h2 : G.Adj x z
  · exact Or.inr (Or.inl h2)
  by_cases h3 : G.Adj y z
  · exact Or.inr (Or.inr h3)
  exact absurd (ind3_false hind hxy hxz hyz h1 h2 h3) (by simp)

/-- A vertex with exactly three non-neighbours gives two disjoint triangles. -/
private theorem two_triangles_case_A (hind : NoInd G) (hk4 : NoK4 G) {p : Fin 7}
    (hp : (NN G p).card = 3) :
    ∃ x y z a b c : Fin 7, Tri G x y z ∧ Tri G a b c ∧
      Disjoint ({x, y, z} : Finset (Fin 7)) {a, b, c} := by
  obtain ⟨u, w, q, huw, huq, hwq, hnne⟩ := Finset.card_eq_three.mp hp
  have hmemN : ∀ a ∈ ({u, w, q} : Finset (Fin 7)), a ≠ p ∧ ¬ G.Adj p a := by
    intro a ha
    rw [← hnne] at ha
    exact mem_NN.mp ha
  have hu : u ∈ ({u, w, q} : Finset (Fin 7)) := by simp
  have hw : w ∈ ({u, w, q} : Finset (Fin 7)) := by simp
  have hq : q ∈ ({u, w, q} : Finset (Fin 7)) := by simp
  have hT1 : Tri G u w q :=
    ⟨huw, huq, hwq,
      F hind (hmemN u hu).1.symm (hmemN w hw).1.symm huw (hmemN u hu).2 (hmemN w hw).2,
      F hind (hmemN u hu).1.symm (hmemN q hq).1.symm huq (hmemN u hu).2 (hmemN q hq).2,
      F hind (hmemN w hw).1.symm (hmemN q hq).1.symm hwq (hmemN w hw).2 (hmemN q hq).2⟩
  have hcard3 : ({u, w, q} : Finset (Fin 7)).card = 3 := by simp [huw, huq, hwq]
  have hdeg : G.degree p = 3 := by
    have h := card_NN_add_degree (G := G) p
    rw [hnne, hcard3] at h
    omega
  obtain ⟨x, y, z, hxy, hxz, hyz, hn4⟩ :=
    Finset.card_eq_three.mp ((SimpleGraph.card_neighborFinset_eq_degree G p).trans hdeg)
  have hx : x ∈ G.neighborFinset p := by rw [hn4]; simp
  have hy : y ∈ G.neighborFinset p := by rw [hn4]; simp
  have hz : z ∈ G.neighborFinset p := by rw [hn4]; simp
  have hNp : ∀ a ∈ ({u, w, q} : Finset (Fin 7)), a ∈ NN G p := by
    intro a ha
    rw [hnne]
    exact ha
  obtain ⟨x', y', hadj, hx'v, hy'v⟩ : ∃ x' y' : Fin 7, G.Adj x' y' ∧
      x' ∈ G.neighborFinset p ∧ y' ∈ G.neighborFinset p := by
    rcases edge_of_not_indep hind hxy hxz hyz with h | h | h
    · exact ⟨x, y, h, hx, hy⟩
    · exact ⟨x, z, h, hx, hz⟩
    · exact ⟨y, z, h, hy, hz⟩
  have hTp : Tri G p x' y' :=
    ⟨adj_ne ((G.mem_neighborFinset p x').mp hx'v), adj_ne ((G.mem_neighborFinset p y').mp hy'v),
      adj_ne hadj, (G.mem_neighborFinset p x').mp hx'v, (G.mem_neighborFinset p y').mp hy'v,
      hadj⟩
  have hdisj : Disjoint ({u, w, q} : Finset (Fin 7)) ({p, x', y'} : Finset (Fin 7)) := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb
    have ha' := mem_NN.mp (hNp a ha)
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact ha'.1
    · rcases Finset.mem_insert.mp hb with rfl | hb
      · exact ne_NN_neighbor (hNp a ha) hx'v
      · rw [Finset.mem_singleton.mp hb]
        exact ne_NN_neighbor (hNp a ha) hy'v
  exact ⟨u, w, q, p, x', y', hT1, hTp, hdisj⟩

/-- A vertex of degree 4, when no vertex has 3 non-neighbours, gives two disjoint triangles. -/
private theorem two_triangles_case_B (hind : NoInd G) (hk4 : NoK4 G) {v : Fin 7} (hv4 : G.degree v = 4)
    (hA : ∀ p : Fin 7, (NN G p).card ≠ 3) :
    ∃ x y z a b c : Fin 7, Tri G x y z ∧ Tri G a b c ∧
      Disjoint ({x, y, z} : Finset (Fin 7)) {a, b, c} := by
  have hvnn : (NN G v).card = 2 := by
    have h := card_NN_add_degree (G := G) v
    omega
  obtain ⟨u, w, huw, hnn⟩ := Finset.card_eq_two.mp hvnn
  have huN : u ∈ NN G v := by rw [hnn]; simp
  have hwN : w ∈ NN G v := by rw [hnn]; simp
  have hu' := mem_NN.mp huN
  have hw' := mem_NN.mp hwN
  have huw' : G.Adj u w := F hind hu'.1.symm hw'.1.symm huw hu'.2 hw'.2
  have hdu : 4 ≤ G.degree u := by
    have h1 := card_NN_add_degree (G := G) u
    have h2 := hA u
    have h3 := NN_card_le_three hind hk4 u
    omega
  have hdw : 4 ≤ G.degree w := by
    have h1 := card_NN_add_degree (G := G) w
    have h2 := hA w
    have h3 := NN_card_le_three hind hk4 w
    omega
  -- a common neighbour `t` of `u` and `w`
  have hcard1 : 0 < (G.neighborFinset u ∩ G.neighborFinset w).card := by
    have h1 := Finset.card_inter_add_card_union (G.neighborFinset u) (G.neighborFinset w)
    have h2 : (G.neighborFinset u ∪ G.neighborFinset w).card ≤ 7 := by
      calc (G.neighborFinset u ∪ G.neighborFinset w).card ≤ (Finset.univ : Finset (Fin 7)).card :=
        Finset.card_le_card (Finset.subset_univ _)
        _ = 7 := by simp
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at h1
    omega
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hcard1
  have ht1 : t ∈ G.neighborFinset u := (Finset.mem_inter.mp ht).1
  have ht2 : t ∈ G.neighborFinset w := (Finset.mem_inter.mp ht).2
  have hT1 : Tri G u w t :=
    ⟨huw, adj_ne ((G.mem_neighborFinset u t).mp ht1), adj_ne ((G.mem_neighborFinset w t).mp ht2),
      huw', (G.mem_neighborFinset u t).mp ht1, (G.mem_neighborFinset w t).mp ht2⟩
  -- three neighbours of `v` that are not `t`
  have hv4' : (G.neighborFinset v).card = 4 :=
    (SimpleGraph.card_neighborFinset_eq_degree G v).trans hv4
  have hScard : 3 ≤ ((G.neighborFinset v).erase t).card := by
    by_cases htv : t ∈ G.neighborFinset v
    · rw [Finset.card_erase_of_mem htv, hv4']
    · have heq : (G.neighborFinset v).erase t = G.neighborFinset v := by
        ext a
        simp only [Finset.mem_erase]
        exact ⟨fun h => h.2, fun h => ⟨fun h' => htv (h' ▸ h), h⟩⟩
      rw [heq, hv4']
      simp
  obtain ⟨t', ht's, ht'c⟩ := Finset.exists_subset_card_eq hScard
  obtain ⟨x, y, z, hxy, hxz, hyz, ht'eq⟩ := Finset.card_eq_three.mp ht'c
  rw [ht'eq] at ht's
  have hxE : x ∈ (G.neighborFinset v).erase t := ht's (by simp)
  have hyE : y ∈ (G.neighborFinset v).erase t := ht's (by simp)
  have hzE : z ∈ (G.neighborFinset v).erase t := ht's (by simp)
  have hxv : x ∈ G.neighborFinset v := (Finset.mem_erase.mp hxE).2
  have hyv : y ∈ G.neighborFinset v := (Finset.mem_erase.mp hyE).2
  have hzv : z ∈ G.neighborFinset v := (Finset.mem_erase.mp hzE).2
  obtain ⟨x', y', hadj, hx't, hy't, hx'v, hy'v⟩ : ∃ x' y' : Fin 7, G.Adj x' y' ∧ x' ≠ t ∧
      y' ≠ t ∧ x' ∈ G.neighborFinset v ∧ y' ∈ G.neighborFinset v := by
    rcases edge_of_not_indep hind hxy hxz hyz with h | h | h
    · exact ⟨x, y, h, (Finset.mem_erase.mp hxE).1, (Finset.mem_erase.mp hyE).1, hxv, hyv⟩
    · exact ⟨x, z, h, (Finset.mem_erase.mp hxE).1, (Finset.mem_erase.mp hzE).1, hxv, hzv⟩
    · exact ⟨y, z, h, (Finset.mem_erase.mp hyE).1, (Finset.mem_erase.mp hzE).1, hyv, hzv⟩
  have hT2 : Tri G v x' y' :=
    ⟨adj_ne ((G.mem_neighborFinset v x').mp hx'v), adj_ne ((G.mem_neighborFinset v y').mp hy'v),
      adj_ne hadj, (G.mem_neighborFinset v x').mp hx'v, (G.mem_neighborFinset v y').mp hy'v,
      hadj⟩
  have htv : t ≠ v := fun h => hu'.2 (by rw [← h]; exact ((G.mem_neighborFinset u t).mp ht1).symm)
  have hdisj : Disjoint ({u, w, t} : Finset (Fin 7)) ({v, x', y'} : Finset (Fin 7)) := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hu'.1
      · rcases Finset.mem_insert.mp hb with rfl | hb
        · exact ne_NN_neighbor huN hx'v
        · rw [Finset.mem_singleton.mp hb]
          exact ne_NN_neighbor huN hy'v
    · rcases Finset.mem_insert.mp ha with rfl | ha
      · rcases Finset.mem_insert.mp hb with rfl | hb
        · exact hw'.1
        · rcases Finset.mem_insert.mp hb with rfl | hb
          · exact ne_NN_neighbor hwN hx'v
          · rw [Finset.mem_singleton.mp hb]
            exact ne_NN_neighbor hwN hy'v
      · rw [Finset.mem_singleton.mp ha]
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact htv
        · rcases Finset.mem_insert.mp hb with rfl | hb
          · exact hx't.symm
          · rw [Finset.mem_singleton.mp hb]
            exact hy't.symm
  exact ⟨u, w, t, v, x', y', hT1, hT2, hdisj⟩

/-- Two disjoint triangles exist. -/
private theorem two_triangles (hind : NoInd G) (hk4 : NoK4 G) :
    ∃ x y z a b c : Fin 7, Tri G x y z ∧ Tri G a b c ∧
      Disjoint ({x, y, z} : Finset (Fin 7)) {a, b, c} := by
  by_cases hA : ∃ p : Fin 7, (NN G p).card = 3
  · obtain ⟨p, hp⟩ := hA
    exact two_triangles_case_A hind hk4 hp
  · push Not at hA
    obtain ⟨v, hv4⟩ := exists_degree_four hind hk4
    exact two_triangles_case_B hind hk4 hv4 hA

end Helpers

section Seventh

/-- A triangle and a vertex `r` adjacent to all of it would be a 4-clique. So `r` has at most
two neighbours in each triangle. -/
private theorem inter_card_le_two (hk4 : NoK4 G) {r x y z : Fin 7} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (hT : Tri G x y z) (hr : r ≠ x ∧ r ≠ y ∧ r ≠ z) :
    (G.neighborFinset r ∩ ({x, y, z} : Finset (Fin 7))).card ≤ 2 := by
  obtain ⟨hx1, hx2, hx3, hxy', hxz', hyz'⟩ := hT
  by_contra hlt
  have hall : ∀ p ∈ ({x, y, z} : Finset (Fin 7)), G.Adj r p := by
    intro p hp
    by_contra hna
    have hsub : G.neighborFinset r ∩ ({x, y, z} : Finset (Fin 7)) ⊆
        ({x, y, z} : Finset (Fin 7)).erase p := by
      intro q hq
      rw [Finset.mem_inter] at hq
      refine Finset.mem_erase.mpr ⟨?_, hq.2⟩
      intro h
      rw [h] at hq
      exact (G.mem_neighborFinset r p).not.mpr hna hq.1
    have hle := Finset.card_le_card hsub
    have hc3 : ({x, y, z} : Finset (Fin 7)).card = 3 := by simp [hxy, hxz, hyz]
    rw [Finset.card_erase_of_mem hp, hc3] at hle
    omega
  exact k4_false hk4 hr.1 hr.2.1 hr.2.2 hx1 hx2 hx3 (hall x (by simp)) (hall y (by simp))
    (hall z (by simp)) hxy' hxz' hyz'

/-- Two neighbours of `r` in the triangle make the intersection large. -/
private theorem two_le_inter_card {r x y z p q : Fin 7} (hp : p ∈ ({x, y, z} : Finset (Fin 7)))
    (hq : q ∈ ({x, y, z} : Finset (Fin 7))) (hpq : p ≠ q) (hrp : G.Adj r p) (hrq : G.Adj r q) :
    2 ≤ (G.neighborFinset r ∩ ({x, y, z} : Finset (Fin 7))).card := by
  have hsub : ({p, q} : Finset (Fin 7)) ⊆ G.neighborFinset r ∩ {x, y, z} := by
    intro a ha
    rcases Finset.mem_insert.mp ha with h | ha
    · rw [h]
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset r p).mpr hrp, hp⟩
    · rw [Finset.mem_singleton.mp ha]
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset r q).mpr hrq, hq⟩
  calc 2 = ({p, q} : Finset (Fin 7)).card := by simp [hpq]
    _ ≤ _ := Finset.card_le_card hsub

/-- Each element of a set inside `{a, b, c}` is one of the three vertices. -/
private theorem mem_of_sub_three {a b c : Fin 7} {s : Finset (Fin 7)} (hs : s ⊆ {a, b, c})
    {q : Fin 7} (hq : q ∈ s) : q = a ∨ q = b ∨ q = c := by
  rcases Finset.mem_insert.mp (hs hq) with h | h
  · exact Or.inl h
  · rcases Finset.mem_insert.mp h with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Finset.mem_singleton.mp h))

/-- If `r` is not adjacent to two of three listed vertices, the intersection is small. -/
private theorem inter_card_le_one {r a b c : Fin 7} {s : Finset (Fin 7)} (hs : s ⊆ {a, b, c})
    (hb : ¬ G.Adj r b) (hc : ¬ G.Adj r c) : (G.neighborFinset r ∩ s).card ≤ 1 := by
  have hsub : G.neighborFinset r ∩ s ⊆ ({a} : Finset (Fin 7)) := by
    intro q hq
    rw [Finset.mem_inter] at hq
    rcases mem_of_sub_three hs hq.2 with h | h | h
    · rw [Finset.mem_singleton]
      exact h
    · exact absurd ((G.mem_neighborFinset r b).mp (by rw [← h]; exact hq.1)) hb
    · exact absurd ((G.mem_neighborFinset r c).mp (by rw [← h]; exact hq.1)) hc
  calc _ ≤ ({a} : Finset (Fin 7)).card := Finset.card_le_card hsub
    _ = 1 := by simp

/-- If `r` is adjacent to none of three listed vertices, the intersection is empty. -/
private theorem inter_card_eq_zero {r a b c : Fin 7} {s : Finset (Fin 7)} (hs : s ⊆ {a, b, c})
    (ha : ¬ G.Adj r a) (hb : ¬ G.Adj r b) (hc : ¬ G.Adj r c) :
    (G.neighborFinset r ∩ s).card = 0 := by
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro q hq
  rw [Finset.mem_inter] at hq
  rcases mem_of_sub_three hs hq.2 with h | h | h
  · exact ha ((G.mem_neighborFinset r a).mp (by rw [← h]; exact hq.1))
  · exact hb ((G.mem_neighborFinset r b).mp (by rw [← h]; exact hq.1))
  · exact hc ((G.mem_neighborFinset r c).mp (by rw [← h]; exact hq.1))

/-- The other orders of a triangle. -/
private theorem tri_xzy {x y z : Fin 7} (h : Tri G x y z) : Tri G x z y := by
  obtain ⟨a1, a2, a3, e1, e2, e3⟩ := h
  exact ⟨a2, a1, a3.symm, e2, e1, e3.symm⟩

private theorem tri_yxz {x y z : Fin 7} (h : Tri G x y z) : Tri G y x z := by
  obtain ⟨a1, a2, a3, e1, e2, e3⟩ := h
  exact ⟨a1.symm, a3, a2, e1.symm, e3, e2⟩

private theorem tri_yzx {x y z : Fin 7} (h : Tri G x y z) : Tri G y z x := by
  obtain ⟨a1, a2, a3, e1, e2, e3⟩ := h
  exact ⟨a3, a1.symm, a2.symm, e3, e1.symm, e2.symm⟩

private theorem tri_zxy {x y z : Fin 7} (h : Tri G x y z) : Tri G z x y := by
  obtain ⟨a1, a2, a3, e1, e2, e3⟩ := h
  exact ⟨a2.symm, a3.symm, a1, e2.symm, e3.symm, e1⟩

/-- The other orders of three vertices give the same finset. -/
private theorem perm_xzy (x y z : Fin 7) : ({x, z, y} : Finset (Fin 7)) = {x, y, z} := by
  ext d
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

private theorem perm_yxz (x y z : Fin 7) : ({y, x, z} : Finset (Fin 7)) = {x, y, z} := by
  ext d
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

private theorem perm_yzx (x y z : Fin 7) : ({y, z, x} : Finset (Fin 7)) = {x, y, z} := by
  ext d
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

private theorem perm_zxy (x y z : Fin 7) : ({z, x, y} : Finset (Fin 7)) = {x, y, z} := by
  ext d
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

private theorem subset_yxz (x y z : Fin 7) : ({x, y, z} : Finset (Fin 7)) ⊆ {y, x, z} := by
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd ⊢
  tauto

/-- If `r` is not adjacent to the first two of three listed vertices, the intersection is
small. -/
private theorem subset_cab (a b c : Fin 7) : ({a, b, c} : Finset (Fin 7)) ⊆ {c, a, b} := by
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd ⊢
  tauto

private theorem inter_card_le_one_ab {r a b c : Fin 7} {s : Finset (Fin 7)} (hs : s ⊆ {a, b, c})
    (ha : ¬ G.Adj r a) (hb : ¬ G.Adj r b) : (G.neighborFinset r ∩ s).card ≤ 1 :=
  inter_card_le_one (hs.trans (subset_cab a b c)) ha hb

/-- If `r` has exactly two neighbours in the triangle, they form a triangle with the third
vertex. -/
private theorem pattern_two (hk4 : NoK4 G) {r x y z : Fin 7} (hT : Tri G x y z)
    (hr : r ≠ x ∧ r ≠ y ∧ r ≠ z)
    (h2 : (G.neighborFinset r ∩ ({x, y, z} : Finset (Fin 7))).card = 2) :
    ∃ p q s : Fin 7, G.Adj r p ∧ G.Adj r q ∧ ¬ G.Adj r s ∧ Tri G p q s ∧
      ({p, q, s} : Finset (Fin 7)) = {x, y, z} := by
  have hsub : ({x, y, z} : Finset (Fin 7)) ⊆ {x, y, z} := le_rfl
  by_cases hrx : G.Adj r x
  · by_cases hry : G.Adj r y
    · by_cases hrz : G.Adj r z
      · obtain ⟨t1, t2, t3, exy, exz, eyz⟩ := id hT
        exact (k4_false hk4 hr.1 hr.2.1 hr.2.2 t1 t2 t3 hrx hry hrz exy exz eyz).elim
      · exact ⟨x, y, z, hrx, hry, hrz, hT, rfl⟩
    · by_cases hrz : G.Adj r z
      · exact ⟨x, z, y, hrx, hrz, hry, tri_xzy hT, perm_xzy x y z⟩
      · have hle := inter_card_le_one hsub hry hrz
        omega
  · by_cases hry : G.Adj r y
    · by_cases hrz : G.Adj r z
      · exact ⟨y, z, x, hry, hrz, hrx, tri_yzx hT, perm_yzx x y z⟩
      · have hle := inter_card_le_one (subset_yxz x y z) hrx hrz
        omega
    · by_cases hrz : G.Adj r z
      · have hle := inter_card_le_one_ab hsub hrx hry
        omega
      · have hle := inter_card_le_one hsub hry hrz
        omega

/-- If `r` has exactly one neighbour in the triangle, it forms a triangle with the other two. -/
private theorem pattern_one {r x y z : Fin 7} (hT : Tri G x y z)
    (h1 : (G.neighborFinset r ∩ ({x, y, z} : Finset (Fin 7))).card = 1) :
    ∃ p q s : Fin 7, G.Adj r p ∧ ¬ G.Adj r q ∧ ¬ G.Adj r s ∧ Tri G p q s ∧
      ({p, q, s} : Finset (Fin 7)) = {x, y, z} := by
  have hx : x ∈ ({x, y, z} : Finset (Fin 7)) := by simp
  have hy : y ∈ ({x, y, z} : Finset (Fin 7)) := by simp
  have hz : z ∈ ({x, y, z} : Finset (Fin 7)) := by simp
  have hsub : ({x, y, z} : Finset (Fin 7)) ⊆ {x, y, z} := le_rfl
  obtain ⟨t1, t2, t3, -, -, -⟩ := id hT
  by_cases hrx : G.Adj r x
  · by_cases hry : G.Adj r y
    · have hbig := two_le_inter_card hx hy t1 hrx hry
      omega
    · by_cases hrz : G.Adj r z
      · have hbig := two_le_inter_card hx hz t2 hrx hrz
        omega
      · exact ⟨x, y, z, hrx, hry, hrz, hT, rfl⟩
  · by_cases hry : G.Adj r y
    · by_cases hrz : G.Adj r z
      · have hbig := two_le_inter_card hy hz t3 hry hrz
        omega
      · exact ⟨y, x, z, hry, hrx, hrz, tri_yxz hT, perm_yxz x y z⟩
    · by_cases hrz : G.Adj r z
      · exact ⟨z, x, y, hrz, hrx, hry, tri_zxy hT, perm_zxy x y z⟩
      · have h0 := inter_card_eq_zero hsub hrx hry hrz
        omega

/-- The seven vertices in the position of the spindle fill the vertex set. -/
private theorem seven_set (r p q s p' q' s' : Fin 7) :
    ({r, s, s', p, q, p', q'} : Finset (Fin 7)) = insert r ({p, q, s} ∪ {p', q', s'}) := by
  ext d
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
  · rintro (rfl | (rfl | rfl | rfl) | rfl | rfl | rfl) <;> simp

set_option maxHeartbeats 1000000 in
/-- Lemma 3.6 of Bucić and Sudakov (arXiv 2007.03667): a graph on 7 vertices without an
independent 3-set and without a 4-clique contains the Moser spindle `M` as a subgraph. -/
theorem spindle_lemma (G : SimpleGraph (Fin 7)) (hind : NoInd G) (hk4 : NoK4 G) :
    SimpleGraph.IsContained M G := by
  obtain ⟨x, y, z, a, b, c, hT1, hT2, hdj⟩ := two_triangles hind hk4
  obtain ⟨t1, t2, t3, -, -, -⟩ := id hT1
  obtain ⟨u1, u2, u3, -, -, -⟩ := id hT2
  have hc3 : ({x, y, z} : Finset (Fin 7)).card = 3 := by simp [t1, t2, t3]
  have hc3' : ({a, b, c} : Finset (Fin 7)).card = 3 := by simp [u1, u2, u3]
  have hcard6 : (({x, y, z} ∪ {a, b, c} : Finset (Fin 7))).card = 6 := by
    rw [Finset.card_union_of_disjoint hdj, hc3, hc3']
  have h7 : (Finset.univ \ ({x, y, z} ∪ {a, b, c} : Finset (Fin 7))).card = 1 := by
    have h := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 7))
      ({x, y, z} ∪ {a, b, c})
    rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin, hcard6] at h
    omega
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp h7
  have hrmem : r ∈ Finset.univ \ ({x, y, z} ∪ {a, b, c} : Finset (Fin 7)) := by
    rw [hr]
    simp
  have hrnot : r ∉ ({x, y, z} ∪ {a, b, c} : Finset (Fin 7)) := (Finset.mem_sdiff.mp hrmem).2
  have hruniv : insert r ({x, y, z} ∪ {a, b, c}) = (Finset.univ : Finset (Fin 7)) := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_insert_of_notMem hrnot, hcard6, Fintype.card_fin]
  -- each vertex is one of the seven
  have hne : ∀ p : Fin 7, p = r ∨ p = x ∨ p = y ∨ p = z ∨ p = a ∨ p = b ∨ p = c := by
    intro p
    have hp : p ∈ insert r ({x, y, z} ∪ {a, b, c} : Finset (Fin 7)) := by
      rw [hruniv]
      exact Finset.mem_univ p
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hp
    rcases hp with rfl | (rfl | rfl | rfl) | (rfl | rfl | rfl)
    all_goals simp
  -- `r` is different from the six vertices of the triangles
  have hrne' := hrnot
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hrne'
  obtain ⟨⟨e1, e2, e3⟩, ⟨f1, f2, f3⟩⟩ := hrne'
  have hrx3 : r ≠ x ∧ r ≠ y ∧ r ≠ z := ⟨e1, e2, e3⟩
  have hra3 : r ≠ a ∧ r ≠ b ∧ r ≠ c := ⟨f1, f2, f3⟩
  -- the neighbours of `r` split into the two triangles
  have hsplit : (G.neighborFinset r ∩ ({x, y, z} : Finset (Fin 7))) ∪
      (G.neighborFinset r ∩ ({a, b, c} : Finset (Fin 7))) = G.neighborFinset r := by
    apply Finset.ext
    intro p
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact h
      · exact h
    · intro h
      have hpr : p ≠ r := (adj_ne ((G.mem_neighborFinset r p).mp h)).symm
      rcases hne p with hp | hp | hp | hp | hp | hp
      · exact absurd hp hpr
      · exact Or.inl ⟨h, by simp [hp]⟩
      · exact Or.inl ⟨h, by simp [hp]⟩
      · exact Or.inl ⟨h, by simp [hp]⟩
      · exact Or.inr ⟨h, by simp [hp]⟩
      · exact Or.inr ⟨h, by simp [hp]⟩
  have hk1 : (G.neighborFinset r ∩ ({x, y, z} : Finset (Fin 7))).card ≤ 2 :=
    inter_card_le_two hk4 t1 t2 t3 hT1 hrx3
  have hk2 : (G.neighborFinset r ∩ ({a, b, c} : Finset (Fin 7))).card ≤ 2 :=
    inter_card_le_two hk4 u1 u2 u3 hT2 hra3
  have hdisj2 : Disjoint (G.neighborFinset r ∩ ({x, y, z} : Finset (Fin 7)))
      (G.neighborFinset r ∩ ({a, b, c} : Finset (Fin 7))) :=
    Finset.disjoint_left.mpr fun p hp hq =>
      Finset.disjoint_left.mp hdj (Finset.mem_inter.mp hp).2 (Finset.mem_inter.mp hq).2
  have hdeg : G.degree r = (G.neighborFinset r ∩ ({x, y, z} : Finset (Fin 7))).card +
      (G.neighborFinset r ∩ ({a, b, c} : Finset (Fin 7))).card := by
    exact (SimpleGraph.card_neighborFinset_eq_degree G r).symm.trans
      ((congrArg Finset.card hsplit.symm).trans (Finset.card_union_of_disjoint hdisj2))
  have h3 : 3 ≤ (G.neighborFinset r ∩ ({x, y, z} : Finset (Fin 7))).card +
      (G.neighborFinset r ∩ ({a, b, c} : Finset (Fin 7))).card := by
    rw [← hdeg]
    exact three_le_degree hind hk4 r
  -- tools for the last step
  have hinj7 : ∀ u c₁ c₂ a₁ b₁ a₂ b₂ : Fin 7,
      ({u, c₁, c₂, a₁, b₁, a₂, b₂} : Finset (Fin 7)) = insert r ({x, y, z} ∪ {a, b, c}) →
      Function.Injective (![u, a₁, b₁, c₁, a₂, b₂, c₂] : Fin 7 → Fin 7) := by
    intro u c₁ c₂ a₁ b₁ a₂ b₂ h
    have hcard : ({u, c₁, c₂, a₁, b₁, a₂, b₂} : Finset (Fin 7)).card = 7 := by
      rw [h, Finset.card_insert_of_notMem hrnot, hcard6]
    exact injective_of_card7 u c₁ c₂ a₁ b₁ a₂ b₂ hcard
  -- two vertices in different triangles that are both not adjacent to `r` are adjacent
  have Fx : ∀ p ∈ ({x, y, z} : Finset (Fin 7)), ∀ q ∈ ({a, b, c} : Finset (Fin 7)),
      ¬ G.Adj r p → ¬ G.Adj r q → G.Adj p q := by
    intro p hp q hq h1 h2
    refine F hind (fun h => ?_) (fun h => ?_) (fun h => ?_) h1 h2
    · rw [h] at hrnot
      exact hrnot (Finset.mem_union_left _ hp)
    · rw [h] at hrnot
      exact hrnot (Finset.mem_union_right _ hq)
    · rw [h] at hp
      exact Finset.disjoint_left.mp hdj hp hq
  -- the three possible splits
  have hcase : (G.neighborFinset r ∩ ({x, y, z} : Finset (Fin 7))).card = 2 ∧
        (G.neighborFinset r ∩ ({a, b, c} : Finset (Fin 7))).card = 2 ∨
      (G.neighborFinset r ∩ ({x, y, z} : Finset (Fin 7))).card = 2 ∧
        (G.neighborFinset r ∩ ({a, b, c} : Finset (Fin 7))).card = 1 ∨
      (G.neighborFinset r ∩ ({x, y, z} : Finset (Fin 7))).card = 1 ∧
        (G.neighborFinset r ∩ ({a, b, c} : Finset (Fin 7))).card = 2 := by omega
  rcases hcase with ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩
  · -- split 2 + 2: `r` is the hub
    obtain ⟨p, q, s, hrp, hrq, hrs, hT, hset⟩ := pattern_two hk4 hT1 hrx3 d1
    obtain ⟨p', q', s', hrp', hrq', hrs', hT', hset'⟩ := pattern_two hk4 hT2 hra3 d2
    obtain ⟨_, _, _, hpq, hps, hqs⟩ := hT
    obtain ⟨_, _, _, hp'q', hp's', hq's'⟩ := hT'
    have hms : s ∈ ({x, y, z} : Finset (Fin 7)) := by rw [← hset]; simp
    have hms' : s' ∈ ({a, b, c} : Finset (Fin 7)) := by rw [← hset']; simp
    have hss' : G.Adj s s' := Fx s hms s' hms' hrs hrs'
    have hset7 : ({r, s, s', p, q, p', q'} : Finset (Fin 7)) =
        insert r ({x, y, z} ∪ {a, b, c}) := by
      rw [seven_set r p q s p' q' s', hset, hset']
    exact spindle_of_hub r s s' p q p' q' (hinj7 r s s' p q p' q' hset7) hrp hrq hpq hps hqs
      hrp' hrq' hp'q' hp's' hq's' hss'
  · -- split 2 + 1: the third vertex of the first triangle is the hub
    obtain ⟨p, q, s, hrp, hrq, hrs, hT, hset⟩ := pattern_two hk4 hT1 hrx3 d1
    obtain ⟨p', q', s', hrp', hrq', hrs', hT', hset'⟩ := pattern_one hT2 d2
    obtain ⟨_, _, _, hpq, hps, hqs⟩ := hT
    obtain ⟨_, _, _, hp'q', hp's', hq's'⟩ := hT'
    have hms : s ∈ ({x, y, z} : Finset (Fin 7)) := by rw [← hset]; simp
    have hmq' : q' ∈ ({a, b, c} : Finset (Fin 7)) := by rw [← hset']; simp
    have hms' : s' ∈ ({a, b, c} : Finset (Fin 7)) := by rw [← hset']; simp
    have hsq' : G.Adj s q' := Fx s hms q' hmq' hrs hrq'
    have hss' : G.Adj s s' := Fx s hms s' hms' hrs hrs'
    have hset7 : ({s, r, p', p, q, q', s'} : Finset (Fin 7)) =
        insert r ({x, y, z} ∪ {a, b, c}) := by
      rw [← hset, ← hset']
      ext d
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
      · rintro (rfl | (rfl | rfl | rfl) | rfl | rfl | rfl) <;> simp
    exact spindle_of_hub s r p' p q q' s' (hinj7 s r p' p q q' s' hset7) hps.symm hqs.symm hpq
      hrp.symm hrq.symm hsq' hss' hq's' hp'q'.symm hp's'.symm hrp'
  · -- split 1 + 2: the third vertex of the second triangle is the hub
    obtain ⟨p, q, s, hrp, hrq, hrs, hT, hset⟩ := pattern_one hT1 d1
    obtain ⟨p', q', s', hrp', hrq', hrs', hT', hset'⟩ := pattern_two hk4 hT2 hra3 d2
    obtain ⟨_, _, _, hpq, hps, hqs⟩ := hT
    obtain ⟨_, _, _, hp'q', hp's', hq's'⟩ := hT'
    have hmq : q ∈ ({x, y, z} : Finset (Fin 7)) := by rw [← hset]; simp
    have hms : s ∈ ({x, y, z} : Finset (Fin 7)) := by rw [← hset]; simp
    have hms' : s' ∈ ({a, b, c} : Finset (Fin 7)) := by rw [← hset']; simp
    have hs'q : G.Adj s' q := (Fx q hmq s' hms' hrq hrs').symm
    have hs's : G.Adj s' s := (Fx s hms s' hms' hrs hrs').symm
    have hset7 : ({s', r, p, p', q', q, s} : Finset (Fin 7)) =
        insert r ({x, y, z} ∪ {a, b, c}) := by
      rw [← hset, ← hset']
      ext d
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
      · rintro (rfl | (rfl | rfl | rfl) | rfl | rfl | rfl) <;> simp
    exact spindle_of_hub s' r p p' q' q s (hinj7 s' r p p' q' q s hset7) hp's'.symm
      hq's'.symm hp'q' hrp'.symm hrq'.symm hs'q hs's hqs hpq.symm hps.symm hrp

end Seventh

end OMA.Erdos813UpperSpindle

theorem OMA.solution : OMA.R_Erdos813_erdos_813_variants_upper_R2.H1 := by
  intro G hind hk4
  exact OMA.Erdos813UpperSpindle.spindle_lemma G hind hk4
