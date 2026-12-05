import OMAReductions.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1_H2_R1_H4_R1

/-!
# Center degree and outer-layer obstructions for Conjecture 133

Let p be the maximum number of vertices in an induced path. For a center c
of degree d, an outer vertex is a vertex outside c and its neighborhood.
The triangle- and square-free hypotheses make every outer vertex adjacent
to a unique parent, with a matching between any two parent fibers.

If d=p−2, the strict density forces more than d(d−1) outer vertices to have
outer degree d−1. Otherwise, at every center the outer graph is (p−4)-degenerate.
A denser induced core would contain a rooted induced path which extends
through its parent, the center, and an unused parent to p+1 vertices.
Handshaking also gives a strict lower bound for the outer layer size.

The common-neighbor and parent-fiber arguments build on the branch analysis
in reduction R1.H1.R1.H2.R1 (PR #7401). The triangle-free
girth-five target was isolated in subreduction PR #14796. The rooted
minimum-degree path result appears in Aravind et al., arXiv:1912.13328,
Lemma 16. We give the needed existence argument by counting blocked neighbors.
-/

namespace OMAGraph133RadiusLayers
open SimpleGraph Finset

section Geometry
variable {V : Type*} (G : SimpleGraph V)

/-- Two distinct vertices have at most one common neighbour when there is no square. -/
theorem common_eq (hC : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) {x p s t : V}
    (hs : G.Adj x s) (hsp : G.Adj s p) (ht : G.Adj x t)
    (htp : G.Adj t p) (hxp : x ≠ p) : s = t := by
  by_contra hst
  exact hC ⟨x, s, p, t, hs.ne, hxp, ht.ne, hsp.ne, hst,
    htp.ne.symm, hs, hsp, htp.symm, ht.symm⟩

/-- At an eccentricity-at-most-two center an outer vertex has extended distance two. -/
theorem outer_edist_two {c x : V} (hc : G.eccent c ≤ 2)
    (hx : (x ≠ c ∧ ¬ G.Adj c x)) : G.edist c x = 2 := by
  apply le_antisymm (G.edist_le_eccent.trans hc)
  by_contra h
  have hd : G.edist c x ≤ 1 := ENat.lt_two_iff.mp (lt_of_not_ge h)
  rcases (G.edist_le_one_iff_adj_or_eq).mp hd with he | he
  · exact hx.2 he
  · exact hx.1 he.symm

/-- Every outer vertex has a unique parent among the root's neighbors. -/
theorem outer_has_unique_parent (hC : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    {c x : V} (hc : G.eccent c ≤ 2) (hx : (x ≠ c ∧ ¬ G.Adj c x)) :
    ∃! a, (G.Adj c a ∧ G.Adj a x) := by
  obtain ⟨_, _, a, ha⟩ := (G.edist_eq_two_iff.mp
    (outer_edist_two G hc hx))
  have hpa := G.mem_commonNeighbors.mp ha
  refine ⟨a, ⟨hpa.1, hpa.2.symm⟩, ?_⟩
  intro b hb
  exact common_eq G hC hb.1 hb.2 hpa.1 hpa.2.symm hx.1.symm

/-- No outer edge can lie inside one fiber of the parent relation. -/
theorem outer_edge_parents_ne (hT : (¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)) {c x y a b : V}
    (ha : (G.Adj c a ∧ G.Adj a x)) (hb : (G.Adj c b ∧ G.Adj b y))
    (hxy : G.Adj x y) : a ≠ b := by
  intro h
  subst b
  exact hT ⟨a, x, y, ha.2, hxy, hb.2.symm⟩

/-- Every outer vertex has at most one neighbor in any fixed parent fiber. -/
theorem fixed_fiber_neighbor_unique (hC : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) {c x y z b : V}
    (hx : (x ≠ c ∧ ¬ G.Adj c x)) (hy : (G.Adj c b ∧ G.Adj b y)) (hz : (G.Adj c b ∧ G.Adj b z))
    (hxy : G.Adj x y) (hxz : G.Adj x z) : y = z := by
  exact common_eq G hC hxy hy.2.symm hxz hz.2.symm
    (fun he => hx.2 (he.symm ▸ hy.1))

/-- All edges are either center-to-inner, parent-to-outer, or outer-to-outer.
This is the geometric edge partition behind the counting identity. -/
theorem edge_partition (hT : (¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)) {c x y : V} (hxy : G.Adj x y) :
    (x = c ∧ G.Adj c y) ∨ (y = c ∧ G.Adj c x) ∨
    ((y ≠ c ∧ ¬ G.Adj c y) ∧ (G.Adj c x ∧ G.Adj x y)) ∨
    ((x ≠ c ∧ ¬ G.Adj c x) ∧ (G.Adj c y ∧ G.Adj y x)) ∨
    ((x ≠ c ∧ ¬ G.Adj c x) ∧ (y ≠ c ∧ ¬ G.Adj c y)) := by
  classical
  by_cases hxc : x = c
  · exact Or.inl ⟨hxc, hxc ▸ hxy⟩
  by_cases hyc : y = c
  · exact Or.inr (Or.inl ⟨hyc, hyc ▸ hxy.symm⟩)
  by_cases hcx : G.Adj c x
  · have hcy : ¬ G.Adj c y := fun h => hT ⟨c, x, y, hcx, hxy, h.symm⟩
    exact Or.inr (Or.inr (Or.inl ⟨⟨hyc, hcy⟩, hcx, hxy⟩))
  by_cases hcy : G.Adj c y
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨hxc, hcx⟩, hcy, hxy.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨hxc, hcx⟩, ⟨hyc, hcy⟩⟩)))

end Geometry

variable {V : Type*} [Fintype V]

/-- The radius-two root and parent edges have cardinality exactly (n-1);
all remaining edges are edges of the induced outer subgraph. -/
theorem edge_count_eq (G : SimpleGraph V) (c : V)
    (hT : (¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)) (hC : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) (hc : G.eccent c ≤ 2) :
    Nat.card G.edgeSet = Fintype.card V - 1 +
      Nat.card (G.induce {x | (x ≠ c ∧ ¬ G.Adj c x)}).edgeSet := by
  classical
  let prev : V → V := fun x =>
    if hx : (x ≠ c ∧ ¬ G.Adj c x) then Classical.choose (outer_has_unique_parent G hC hc hx).exists
    else c
  have hparent (x : V) (hx : (x ≠ c ∧ ¬ G.Adj c x)) : (G.Adj c (prev x) ∧ G.Adj (prev x) x) := by
    simp only [prev, dif_pos hx]
    exact Classical.choose_spec (outer_has_unique_parent G hC hc hx).exists
  have hprevInner (x : V) (hx : G.Adj c x) : prev x = c := by
    have hno : ¬ (x ≠ c ∧ ¬ G.Adj c x) := fun h => h.2 hx
    simp only [prev, dif_neg hno]
  have hprevAdj (x : V) (hx : x ≠ c) : G.Adj (prev x) x := by
    by_cases hxO : (x ≠ c ∧ ¬ G.Adj c x)
    · exact (hparent x hxO).2
    · have hh : G.Adj c x := by
        by_contra hn
        exact hxO ⟨hx, hn⟩
      rw [hprevInner x hh]
      exact hh
  have hprevNotOuter (x : V) : ¬ (prev x ≠ c ∧ ¬ G.Adj c (prev x)) := by
    by_cases hx : (x ≠ c ∧ ¬ G.Adj c x)
    · exact fun hh => hh.2 (hparent x hx).1
    · simp only [prev, dif_neg hx]
      exact fun hh => hh.1 rfl

  let treeEdges := (Finset.univ.erase c).image (fun x => s(x, prev x))
  let outerVerts : Finset V := Finset.univ.filter (fun v : V => v ≠ c ∧ ¬ G.Adj c v)
  let inOuter : Sym2 V → Prop := fun e => e.toFinset ⊆ outerVerts

  have hinj : Set.InjOn (fun x => (s(x, prev x) : Sym2 V))
      ↑(Finset.univ.erase c : Finset V) := by
    intro x hx y hy he
    rcases Sym2.eq_iff.mp he with h | h
    · exact h.1
    · have hxne := (Finset.mem_erase.mp (Finset.mem_coe.mp hx)).1
      have hyne := (Finset.mem_erase.mp (Finset.mem_coe.mp hy)).1
      have hn := hprevNotOuter y
      rw [← h.1] at hn
      have hcx : G.Adj c x := by
        by_contra hno
        exact hn ⟨hxne,hno⟩
      exact (hyne (h.2.symm.trans (hprevInner x hcx))).elim

  have hcardTree : treeEdges.card = Fintype.card V - 1 := by
    change ((Finset.univ.erase c).image (fun x => s(x, prev x))).card = _
    rw [Finset.card_image_iff.mpr hinj, Finset.card_erase_of_mem (Finset.mem_univ c),
      Finset.card_univ]

  have htree : treeEdges = G.edgeFinset.filter (fun e => ¬ inOuter e) := by
    ext e
    constructor
    · intro he
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
      have hxne := (Finset.mem_erase.mp hx).1
      refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr
        (G.mem_edgeSet.mpr (hprevAdj x hxne).symm), ?_⟩
      intro h
      have hv : prev x ∈ (s(x,prev x) : Sym2 V).toFinset :=
        Sym2.mem_toFinset.mpr (by simp)
      have hmem := h hv
      exact hprevNotOuter x (Finset.mem_filter.mp hmem).2
    · intro he
      obtain ⟨⟨x,y⟩,rfl⟩ := Sym2.mk_surjective e
      obtain ⟨heG,hno⟩ := Finset.mem_filter.mp he
      have hxy : G.Adj x y := G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp heG)
      rcases edge_partition G hT hxy with h | h | h | h | h
      · refine Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr
          ⟨h.2.ne.symm, Finset.mem_univ _⟩, ?_⟩
        change s(y,prev y) = s(x,y)
        rw [h.1, hprevInner y h.2]
        exact Sym2.eq_swap
      · refine Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr
          ⟨h.2.ne.symm, Finset.mem_univ _⟩, ?_⟩
        change s(x,prev x) = s(x,y)
        rw [h.1, hprevInner x h.2]
      · have heq : prev y = x := common_eq G hC (hparent y h.1).1
          (hparent y h.1).2 h.2.1 h.2.2 h.1.1.symm
        refine Finset.mem_image.mpr
          ⟨y, Finset.mem_erase.mpr ⟨h.1.1, Finset.mem_univ _⟩, ?_⟩
        change s(y,prev y) = s(x,y)
        rw [heq]
        exact Sym2.eq_swap
      · have heq : prev x = y := common_eq G hC (hparent x h.1).1
          (hparent x h.1).2 h.2.1 h.2.2 h.1.1.symm
        refine Finset.mem_image.mpr
          ⟨x, Finset.mem_erase.mpr ⟨h.1.1, Finset.mem_univ _⟩, ?_⟩
        change s(x,prev x) = s(x,y)
        rw [heq]
      · exfalso
        apply hno
        intro v hv
        rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hv) with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.2⟩

  have houterSet : (↑outerVerts : Set V) = {x | (x ≠ c ∧ ¬ G.Adj c x)} := by
    ext x
    simp [outerVerts]
  have houterCard : (G.edgeFinset.filter inOuter).card =
      Nat.card (G.induce (↑outerVerts : Set V)).edgeSet := by
    change (G.edgeFinset.filter (fun e => e.toFinset ⊆ outerVerts)).card = _
    rw [G.card_filter_edgeFinset_toFinset_subset outerVerts,
      SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
  have hGcard : Nat.card G.edgeSet = G.edgeFinset.card := by
    rw [SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
  have hcount := Finset.card_filter_add_card_filter_not (s := G.edgeFinset) inOuter
  rw [← htree, hcardTree, houterCard, houterSet, ← hGcard] at hcount
  omega

/-- The induced outer graph has degree at most the center degree minus one. -/
theorem outer_neighbor_card_le_center_sub_one (G : SimpleGraph V) (c : V)
    (hT : (¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)) (hC : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) (hc : G.eccent c ≤ 2)
    (x : {v : V // (v ≠ c ∧ ¬ G.Adj c v)}) :
    Nat.card ((G.induce {v | (v ≠ c ∧ ¬ G.Adj c v)}).neighborSet x) ≤
      Nat.card (G.neighborSet c) - 1 := by
  classical
  let H := G.induce {v | (v ≠ c ∧ ¬ G.Adj c v)}
  let par (v : {v : V // (v ≠ c ∧ ¬ G.Adj c v)}) : V :=
    Classical.choose (outer_has_unique_parent G hC hc v.property).exists
  have hp (v : {v : V // (v ≠ c ∧ ¬ G.Adj c v)}) : (G.Adj c (par v) ∧ G.Adj (par v) v.val) :=
    Classical.choose_spec (outer_has_unique_parent G hC hc v.property).exists
  let S := (G.neighborFinset c).erase (par x)
  have hxmem : par x ∈ G.neighborFinset c :=
    (G.mem_neighborFinset c (par x)).mpr (hp x).1
  let f (y : H.neighborSet x) : {a : V // a ∈ S} :=
    ⟨par y.val, Finset.mem_erase.mpr
      ⟨(outer_edge_parents_ne G hT (hp x) (hp y.val) y.property).symm,
        (G.mem_neighborFinset c (par y.val)).mpr (hp y.val).1⟩⟩
  have hinj : Function.Injective f := by
    intro y z he
    have heq : par y.val = par z.val := congrArg Subtype.val he
    apply Subtype.ext
    apply Subtype.ext
    apply fixed_fiber_neighbor_unique G hC x.property (hp y.val) ?_ y.property z.property
    rw [heq]
    exact hp z.val
  have hle := Fintype.card_le_of_injective f hinj
  change Fintype.card (H.neighborSet x) ≤ Fintype.card {a : V // a ∈ S} at hle
  rw [Fintype.card_coe] at hle
  change Fintype.card (H.neighborSet x) ≤ ((G.neighborFinset c).erase (par x)).card at hle
  rw [Finset.card_erase_of_mem hxmem, G.card_neighborFinset_eq_degree,
    ← G.card_neighborSet_eq_degree] at hle
  simpa only [Nat.card_eq_fintype_card] using hle

/-- Handshaking in the outer graph converts the degree cap to an edge cap. -/
theorem outer_edges_double_le (G : SimpleGraph V) (c : V)
    (hT : (¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)) (hC : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) (hc : G.eccent c ≤ 2) :
    2 * Nat.card (G.induce {v | (v ≠ c ∧ ¬ G.Adj c v)}).edgeSet ≤
      (Nat.card (G.neighborSet c) - 1) * Nat.card {v : V // (v ≠ c ∧ ¬ G.Adj c v)} := by
  classical
  let H := G.induce {v | (v ≠ c ∧ ¬ G.Adj c v)}
  have hsum : ∑ x, H.degree x = 2 * Nat.card H.edgeSet := by
    rw [H.sum_degrees_eq_twice_card_edges, edgeFinset_card, Nat.card_eq_fintype_card]
  calc
    2 * Nat.card H.edgeSet = ∑ x, H.degree x := hsum.symm
    _ ≤ ∑ _x : {v : V // (v ≠ c ∧ ¬ G.Adj c v)}, (Nat.card (G.neighborSet c) - 1) := by
      apply Finset.sum_le_sum
      intro x _
      have hh := outer_neighbor_card_le_center_sub_one G c hT hC hc x
      rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree] at hh
      exact hh
    _ = _ := by simp [Nat.card_eq_fintype_card, Nat.mul_comm]

/-- The exact cardinality of the center, inner and outer layers. -/
theorem center_layer_card_count (G : SimpleGraph V) (c : V) :
    Fintype.card V = 1 + Nat.card (G.neighborSet c) +
      Nat.card {v : V // (v ≠ c ∧ ¬ G.Adj c v)} := by
  classical
  let W := (Finset.univ : Finset V).erase c
  have hinner : W.filter (G.Adj c) = G.neighborFinset c := by
    ext x
    simp only [W, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => h.2, fun h => ⟨h.ne.symm, h⟩⟩
  have hOuter : W.filter (fun x => ¬ G.Adj c x) =
      (Finset.univ : Finset V).filter (fun v : V => v ≠ c ∧ ¬ G.Adj c v) := by
    ext x
    simp [W]
  have hOuterCard : ((Finset.univ : Finset V).filter (fun v : V => v ≠ c ∧ ¬ G.Adj c v)).card =
      Nat.card {v : V // (v ≠ c ∧ ¬ G.Adj c v)} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h := Finset.card_filter_add_card_filter_not (s := W) (G.Adj c)
  rw [hinner, hOuter, hOuterCard, G.card_neighborFinset_eq_degree,
    ← G.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card] at h
  have hcW : W.card = Fintype.card V - 1 := by simp [W]
  rw [hcW] at h
  have hp : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨c⟩
  omega

/-- If edge density exceeds the center degree, the outer layer has more than
d(d-1) vertices, where d is the center degree. -/
theorem dense_center_outer_card_gt (G : SimpleGraph V) (c : V)
    (hT : (¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)) (hC : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) (hc : G.eccent c ≤ 2)
    (hpos : 1 ≤ Nat.card (G.neighborSet c))
    (hdense : Nat.card (G.neighborSet c) * Fintype.card V < 2 * Nat.card G.edgeSet) :
    Nat.card (G.neighborSet c) * (Nat.card (G.neighborSet c) - 1) <
      Nat.card {v : V // (v ≠ c ∧ ¬ G.Adj c v)} := by
  classical
  set d := Nat.card (G.neighborSet c) with hd
  set s := Nat.card {v : V // (v ≠ c ∧ ¬ G.Adj c v)} with hs
  set e := Nat.card (G.induce {v | (v ≠ c ∧ ¬ G.Adj c v)}).edgeSet with he
  have hN : Fintype.card V = 1+d+s := center_layer_card_count G c
  have hNsub : Fintype.card V - 1 = d+s := by omega
  have hE : Nat.card G.edgeSet = Fintype.card V - 1 + e := edge_count_eq G c hT hC hc
  have hCap : 2*e ≤ (d-1)*s := outer_edges_double_le G c hT hC hc
  have hd1 : d-1+1 = d := by omega
  have hs1 : (d-1)*s+s = d*s := by
    calc
      (d-1)*s+s = (d-1)*s+1*s := by simp
      _ = (d-1+1)*s := (Nat.add_mul _ _ _).symm
      _ = d*s := by rw [hd1]
  have hdsq : d*(d-1)+d = d*d := by
    calc
      d*(d-1)+d = d*(d-1)+d*1 := by simp
      _ = d*((d-1)+1) := (Nat.mul_add _ _ _).symm
      _ = d*d := by rw [hd1]
  rw [hE, hNsub, hN] at hdense
  have h1 : d*(1+d+s) = d+d*d+d*s := by ring
  have h2 : 2*(d+s+e) = 2*d+2*s+2*e := by ring
  rw [h1,h2] at hdense
  omega

/-- Strict density above the center degree forces more than d(d-1) outer
vertices to attain the maximum possible outer degree d-1. -/
theorem dense_center_saturated_card_gt (G : SimpleGraph V) (c : V)
    (hT : (¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)) (hC : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) (hc : G.eccent c ≤ 2)
    (hpos : 2 ≤ Nat.card (G.neighborSet c))
    (hdense : Nat.card (G.neighborSet c) * Fintype.card V < 2 * Nat.card G.edgeSet) :
    Nat.card (G.neighborSet c) * (Nat.card (G.neighborSet c) - 1) <
      Nat.card {x : {v : V // (v ≠ c ∧ ¬ G.Adj c v)} //
        Nat.card ((G.induce {v | (v ≠ c ∧ ¬ G.Adj c v)}).neighborSet x) =
          Nat.card (G.neighborSet c) - 1} := by
  classical
  let H := G.induce {v | (v ≠ c ∧ ¬ G.Adj c v)}
  set d := Nat.card (G.neighborSet c) with hd
  set s := Nat.card {v : V // (v ≠ c ∧ ¬ G.Adj c v)} with hs
  set e := Nat.card H.edgeSet with he
  let P : {v : V // (v ≠ c ∧ ¬ G.Adj c v)} → Prop :=
    fun x => Nat.card (H.neighborSet x) = d-1
  set k := Nat.card {x : {v : V // (v ≠ c ∧ ¬ G.Adj c v)} // P x} with hk
  change d*(d-1) < k
  have hN : Fintype.card V = 1+d+s := center_layer_card_count G c
  have hNsub : Fintype.card V - 1 = d+s := by omega
  have hE : Nat.card G.edgeSet = Fintype.card V - 1 + e := edge_count_eq G c hT hC hc
  have hcap (x : {v : V // (v ≠ c ∧ ¬ G.Adj c v)}) : H.degree x ≤ d-1 := by
    have hh := outer_neighbor_card_le_center_sub_one G c hT hC hc x
    rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree] at hh
    exact hh
  have hP (x : {v : V // (v ≠ c ∧ ¬ G.Adj c v)}) : P x ↔ H.degree x = d-1 := by
    simp only [P, Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
  have hsumLe : ∑ x, H.degree x ≤ ∑ x, ((d-2) + (if P x then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro x _
    have hx := hcap x
    by_cases hp : P x
    · rw [if_pos hp, (hP x).mp hp]
      omega
    · rw [if_neg hp, add_zero]
      have hn : H.degree x ≠ d-1 := fun heq => hp ((hP x).mpr heq)
      omega
  have hsum : ∑ x, H.degree x = 2*e := by
    rw [H.sum_degrees_eq_twice_card_edges, edgeFinset_card, he, Nat.card_eq_fintype_card]
  have hsumConst : (∑ _x : {v : V // (v ≠ c ∧ ¬ G.Adj c v)}, (d-2)) = (d-2)*s := by
    simp [hs, Nat.card_eq_fintype_card, Nat.mul_comm]
  have hsumP : (∑ x : {v : V // (v ≠ c ∧ ¬ G.Adj c v)}, (if P x then 1 else 0)) = k := by
    rw [← Finset.card_filter]
    rw [hk, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Finset.sum_add_distrib, hsumConst, hsumP, hsum] at hsumLe
  have hd1 : d-1+1 = d := by omega
  have hd2 : d-2+2 = d := by omega
  have hprod : (d-2)*s+2*s = d*s := by rw [← Nat.add_mul, hd2]
  have hdsq : d*(d-1)+d = d*d := by
    calc
      d*(d-1)+d = d*(d-1)+d*1 := by simp
      _ = d*((d-1)+1) := (Nat.mul_add _ _ _).symm
      _ = d*d := by rw [hd1]
  rw [hE, hNsub, hN] at hdense
  have h1 : d*(1+d+s) = d+d*d+d*s := by ring
  have h2 : 2*(d+s+e) = 2*d+2*s+2*e := by ring
  rw [h1,h2] at hdense
  omega

end OMAGraph133RadiusLayers

namespace Graph133.PublicPruning

open Finset SimpleGraph

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Erasing a vertex removes one summand from each relevant degree. -/
lemma degree_erase_add [DecidableEq V] (A : Finset V) {v : V} (hv : v ∈ A) (x : V) :
    (A.filter (G.Adj x)).card = ((A.erase v).filter (G.Adj x)).card +
      (if G.Adj x v then 1 else 0) := by
  simp only [Finset.card_filter]
  exact (A.sum_erase_add (fun z => if G.Adj x z then (1 : ℕ) else 0) hv).symm

/-- Erasing a vertex deletes exactly its incident edges twice from the degree sum. -/
lemma degree_sum_erase_add [DecidableEq V] (A : Finset V) {v : V} (hv : v ∈ A) :
    (∑ x ∈ A, (A.filter (G.Adj x)).card) =
      (∑ x ∈ A.erase v, ((A.erase v).filter (G.Adj x)).card) +
        2 * (A.filter (G.Adj v)).card := by
  have hsum : (∑ x ∈ A.erase v, (A.filter (G.Adj x)).card) =
      (∑ x ∈ A.erase v, ((A.erase v).filter (G.Adj x)).card) +
        ∑ x ∈ A.erase v, (if G.Adj x v then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => degree_erase_add G A hv x)
  have hadj : (∑ x ∈ A.erase v, (if G.Adj x v then 1 else 0 : ℕ)) =
      (A.filter (G.Adj v)).card := by
    calc
      _ = ∑ x ∈ A.erase v, (if G.Adj v x then 1 else 0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases h : G.Adj x v
        · simp [h, h.symm]
        · have h' : ¬ G.Adj v x := fun hvx => h hvx.symm
          simp [h, h']
      _ = ∑ x ∈ A, (if G.Adj v x then 1 else 0 : ℕ) := by
        simpa [G.irrefl] using (A.sum_erase_add (fun x => if G.Adj v x then (1 : ℕ) else 0) hv)
      _ = (A.filter (G.Adj v)).card := (Finset.card_filter (G.Adj v) A).symm
  rw [← A.sum_erase_add (fun x => (A.filter (G.Adj x)).card) hv, hsum, hadj]
  omega

/-- Peeling vertices of degree at most `t` preserves strictly positive edge excess. -/
lemma exists_core_from_degree_sum [DecidableEq V] (t : ℕ) (A : Finset V)
    (h : 2 * t * A.card < ∑ v ∈ A, (A.filter (G.Adj v)).card) :
    ∃ U : Finset V, U.Nonempty ∧ U ⊆ A ∧
      ∀ v ∈ U, t + 1 ≤ (U.filter (G.Adj v)).card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    have hne : A.Nonempty := by
      by_contra hA
      have he : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
      simp [he] at h
    by_cases hg : ∀ v ∈ A, t + 1 ≤ (A.filter (G.Adj v)).card
    · exact ⟨A, hne, Subset.rfl, hg⟩
    · push Not at hg
      obtain ⟨v, hv, hd⟩ := hg
      have hcard : (A.erase v).card + 1 = A.card := by
        rw [Finset.card_erase_of_mem hv]
        have : 0 < A.card := Finset.card_pos.mpr hne
        omega
      have hm := degree_sum_erase_add G A hv
      have hdeg : (A.filter (G.Adj v)).card ≤ t := by omega
      have hmul : 2 * t * A.card = 2 * t * (A.erase v).card + 2 * t := by
        rw [← hcard]
        ring
      have hs : 2 * t * (A.erase v).card <
          ∑ x ∈ A.erase v, ((A.erase v).filter (G.Adj x)).card := by omega
      obtain ⟨U, hU, hsub, hmin⟩ := ih (A.erase v) (Finset.erase_ssubset hv) hs
      exact ⟨U, hU, hsub.trans (Finset.erase_subset v A), hmin⟩

/-- The finite-set degree agrees with the degree in the induced graph. -/
lemma filter_card_eq_induce_degree (A : Finset V) (v : A) :
    (A.filter (G.Adj v)).card = (G.induce (A : Set V)).degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hmap : ((G.induce (A : Set V)).neighborFinset v).map
      (Function.Embedding.subtype (fun x => x ∈ A)) = A.filter (G.Adj v) := by
    ext x
    simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
      Function.Embedding.subtype_apply, Finset.mem_filter]
    constructor
    · rintro ⟨y, hxy, rfl⟩
      exact ⟨y.property, hxy⟩
    · rintro ⟨hx, hvx⟩
      exact ⟨⟨x, hx⟩, hvx, rfl⟩
  rw [← hmap, Finset.card_map]

/-- Handshaking in the induced graph, expressed as a finite-set degree sum. -/
lemma degree_sum_eq_twice_induce_edges (A : Finset V) :
    (∑ v ∈ A, (A.filter (G.Adj v)).card) =
      2 * Nat.card (G.induce (A : Set V)).edgeSet := by
  classical
  calc
    _ = ∑ v : A, (A.filter (G.Adj v)).card := by
      rw [← Finset.sum_attach A (fun v => (A.filter (G.Adj v)).card)]
      rfl
    _ = ∑ v : A, (G.induce (A : Set V)).degree v := by
      apply Finset.sum_congr rfl
      intro v _
      exact filter_card_eq_induce_degree G A v
    _ = 2 * Nat.card (G.induce (A : Set V)).edgeSet := by
      rw [SimpleGraph.sum_degrees_eq_twice_card_edges, SimpleGraph.edgeFinset_card,
        Nat.card_eq_fintype_card]
      rfl

/-- A strict edge excess produces a nonempty induced core of minimum degree at least `t+1`. -/
lemma exists_dense_core_of_edge_count [DecidableEq V] (t : ℕ) (A : Finset V)
    (h : t * A.card < Nat.card (G.induce (A : Set V)).edgeSet) :
    ∃ U : Finset V, U.Nonempty ∧ U ⊆ A ∧
      ∀ v ∈ U, t + 1 ≤ (U.filter (G.Adj v)).card := by
  apply exists_core_from_degree_sum G t A
  rw [degree_sum_eq_twice_induce_edges]
  have hm : 2 * t * A.card = 2 * (t * A.card) := by ring
  omega

end Graph133.PublicPruning

namespace Graph133.CenterObstruction

open SimpleGraph Finset OMAGraph133RadiusLayers Graph133.PublicPruning

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- An outer core of minimum degree t+1 forces a path on t+5 vertices if
the center has at least t+3 branches. -/
theorem long_path_from_outer_core [DecidableRel G.Adj] (c : V) {t : ℕ}
    (hT : (¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)) (hC : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) (hc : G.eccent c ≤ 2)
    (ht : 2 ≤ t) (hd : t+3 ≤ Nat.card (G.neighborSet c))
    (U : Finset V) (someU : U.Nonempty) (outerU : ∀ v ∈ U, (v ≠ c ∧ ¬G.Adj c v))
    (minimum : ∀ v ∈ U, t+1 ≤ (U.filter (G.Adj v)).card) : t+5 ≤ G.path := by
  classical
  let PathIn (A : Finset V) (f : ℕ → V) (m : ℕ) : Prop :=
    (∀ i < m, f i ∈ A) ∧
    (∀ i j, i < m → j < m → f i = f j → i = j) ∧
    (∀ i j, i < m → j < m → (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i))
  let consFun (x : V) (f : ℕ → V) (i : ℕ) : V := Nat.casesOn i x f

  have prepend {A : Finset V} {f : ℕ → V} {m : ℕ} (P : PathIn A f m) {x : V}
      (hx : x ∈ A) (hfront : G.Adj x (f 0)) (fresh : ∀ i < m, x ≠ f i)
      (clear : ∀ i, 0 < i → i < m → ¬G.Adj x (f i)) :
      PathIn A (consFun x f) (m+1) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro (_ | i) hi
      · exact hx
      · exact P.1 i (by omega)
    · rintro (_ | i) (_ | j) hi hj he
      · rfl
      · exact False.elim (fresh j (by omega) he)
      · exact False.elim (fresh i (by omega) he.symm)
      · exact congrArg Nat.succ (P.2.1 i j (by omega) (by omega) he)
    · rintro (_ | i) (_ | j) hi hj
      · simp [consFun]
      · change G.Adj x (f j) ↔ 0 + 1 = j.succ ∨ j.succ + 1 = 0
        by_cases hj0 : j = 0
        · simp [hj0, hfront]
        · simp [hj0, clear j (by omega) (by omega)]
      · change G.Adj (f i) x ↔ i.succ + 1 = 0 ∨ 0 + 1 = i.succ
        by_cases hi0 : i = 0
        · simp [hi0, hfront.symm]
        · have hna : ¬ G.Adj (f i) x := fun h => clear i (by omega) (by omega) h.symm
          simp [hi0, hna]
      · change G.Adj (f i) (f j) ↔ _ 
        rw [P.2.2 i j (by omega) (by omega)]
        omega

  have free_front {A : Finset V} {f : ℕ → V} {m t : ℕ}
      (P : PathIn A f m)
      (hm : 0 < m) (ht : 2 ≤ t) (hm' : m ≤ t+1)
      (hd : t ≤ (A.filter (G.Adj (f 0))).card) :
      ∃ x ∈ A, G.Adj x (f 0) ∧ (∀ i < m, x ≠ f i) ∧
        (∀ i, 0 < i → i < m → ¬G.Adj x (f i)) := by
    let N := A.filter (G.Adj (f 0))
    have hN : t ≤ N.card := hd
    by_cases hm1 : m = 1
    · have hne : N.Nonempty := card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := hne
      obtain ⟨hxA, hx0⟩ := mem_filter.mp hx
      refine ⟨x, hxA, hx0.symm, ?_, ?_⟩
      · intro i hi
        have : i = 0 := by omega
        simpa [this] using hx0.ne.symm
      · intro i hi him
        omega
    have h01 : G.Adj (f 0) (f 1) := (P.2.2 0 1 hm (by omega)).mpr (by omega)
    have h1N : f 1 ∈ N := mem_filter.mpr ⟨P.1 _ (by omega), h01⟩
    let B := N.erase (f 1)
    let I := Ico 3 m
    have free : ∃ x ∈ B, ∀ j ∈ I, ¬G.Adj x (f j) := by
      by_contra! h
      let idx (v : V) := if hv : v ∈ B then (h v hv).choose else 0
      have spec (v : V) (hv : v ∈ B) : idx v ∈ I ∧ G.Adj v (f (idx v)) := by
        simpa [idx, hv] using (h v hv).choose_spec
      have small : B.card ≤ I.card := by
        apply card_le_card_of_injOn idx
        · exact fun v hv => (spec v hv).1
        · intro x hx y hy eq
          have xN := (mem_filter.mp (mem_erase.mp hx).2).2
          have yN := (mem_filter.mp (mem_erase.mp hy).2).2
          have xj := (spec x hx).2
          have yj := (spec y hy).2
          rw [← eq] at yj
          obtain ⟨hj3, hjm⟩ := mem_Ico.mp (spec x hx).1
          exact common_eq G hC xN xj yN yj (fun he => by
            have := P.2.1 0 (idx x) hm hjm he
            omega)
      have bcard : B.card + 1 = N.card := card_erase_add_one h1N
      have icard : I.card = m - 3 := Nat.card_Ico 3 m
      omega
    obtain ⟨x, hx, clear⟩ := free
    obtain ⟨hne, hxN⟩ := mem_erase.mp hx
    obtain ⟨hxA, hx0⟩ := mem_filter.mp hxN
    refine ⟨x, hxA, hx0.symm, ?_, ?_⟩
    · intro i hi he
      have hadj : G.Adj (f 0) (f i) := he ▸ hx0
      have := (P.2.2 0 i hm hi).mp hadj
      have ii : i = 1 := by omega
      exact hne (ii ▸ he)
    · intro i hi him hiadj
      by_cases i1 : i = 1
      · subst i
        exact hT ⟨f 0, x, f 1, hx0, hiadj, h01.symm⟩
      by_cases i2 : i = 2
      · subst i
        have h12 := (P.2.2 1 2 (by omega) him).mpr (by omega)
        exact hne (common_eq G hC hx0 hiadj h01 h12 (fun he => by
          have := P.2.1 0 2 hm him he
          omega))
      exact clear i (mem_Ico.mpr ⟨by omega, him⟩) hiadj

  have rooted_path {A : Finset V} {t : ℕ}
      (ht : 2 ≤ t)
      (degree : ∀ v ∈ A, t ≤ (A.filter (G.Adj v)).card) {y : V} (hy : y ∈ A) :
      ∃ f, PathIn A f (t+2) ∧ f (t+1) = y := by
    have grow (k : ℕ) (hk : k ≤ t+1) : ∃ f, PathIn A f (k+1) ∧ f k = y := by
      induction k with
      | zero =>
        refine ⟨fun _ => y, ⟨fun _ _ => hy, fun i j hi hj _ => by omega, ?_⟩, rfl⟩
        intro i j hi hj
        constructor
        · exact fun h => False.elim (G.irrefl h)
        · intro h
          omega
      | succ k ih =>
        obtain ⟨f, P, hr⟩ := ih (by omega)
        obtain ⟨x, hx, hxf, fresh, clear⟩ := free_front P (by omega) ht hk
          (degree _ (P.1 0 (by omega)))
        exact ⟨consFun x f, prepend P hx hxf fresh clear, hr⟩
    exact grow (t+1) (by omega)

  have reverse {A : Finset V} {f : ℕ → V} {m : ℕ} (P : PathIn A f m) :
      PathIn A (fun i => f (m-1-i)) m := by
    refine ⟨?_, ?_, ?_⟩
    · exact fun i hi => P.1 _ (by omega)
    · intro i j hi hj h
      have := P.2.1 (m-1-i) (m-1-j) (by omega) (by omega) h
      omega
    · intro i j hi hj
      rw [P.2.2 _ _ (by omega) (by omega)]
      omega

  have prepend_three {A : Finset V} {f : ℕ → V} {m : ℕ}
      (P : PathIn A f m) {a c b : V} (hca : G.Adj c a) (hbc : G.Adj b c)
      (hba : b ≠ a) (hba' : ¬G.Adj b a) (hfront : G.Adj a (f 0))
      (afresh : ∀ i < m, a ≠ f i) (cfresh : ∀ i < m, c ≠ f i) (bfresh : ∀ i < m, b ≠ f i)
      (aclear : ∀ i, 0 < i → i < m → ¬G.Adj a (f i))
      (cclear : ∀ i < m, ¬G.Adj c (f i)) (bclear : ∀ i < m, ¬G.Adj b (f i)) :
      ∃ q, PathIn univ q (m+3) := by
    have P0 : PathIn univ f m := ⟨fun i _ => mem_univ (f i), P.2.1, P.2.2⟩
    have P1 := prepend P0 (mem_univ a) hfront afresh aclear
    have P2 : PathIn univ (consFun c (consFun a f)) (m+2) := by
      refine prepend (A := (univ : Finset V)) (f := consFun a f) (m := m+1)
        P1 (mem_univ c) hca ?_ ?_
      · rintro (_ | i) hi
        · exact hca.ne
        · exact cfresh _ (by omega)
      · rintro (_ | i) hi him
        · omega
        · exact cclear _ (by omega)
    refine ⟨_, prepend P2 (mem_univ b) hbc ?_ ?_⟩
    · rintro (_ | _ | i) hi
      · exact hbc.ne
      · exact hba
      · exact bfresh _ (by omega)
    · rintro (_ | _ | i) hi him
      · omega
      · exact hba'
      · exact bclear _ (by omega)

  obtain ⟨y, hy⟩ := someU
  let col (v : V) := if hv : (v ≠ c ∧ ¬G.Adj c v) then (outer_has_unique_parent G hC hc hv).exists.choose else c
  have parent (v : V) (hv : (v ≠ c ∧ ¬G.Adj c v)) : (G.Adj c (col v) ∧ G.Adj (col v) v) := by
    simpa [col, hv] using (outer_has_unique_parent G hC hc hv).exists.choose_spec
  have only_parent {v a : V} (hv : (v ≠ c ∧ ¬G.Adj c v)) (hx : (G.Adj c a ∧ G.Adj a v)) : col v = a :=
    (outer_has_unique_parent G hC hc hv).unique (parent v hv) hx
  let a := col y
  obtain ⟨hca, hay⟩ := parent y (outerU _ hy)
  let keep (v : V) : Prop := v = y ∨ ¬G.Adj a v
  let B := U.filter keep
  have hyB : y ∈ B := mem_filter.mpr ⟨hy, Or.inl rfl⟩
  have minB (v : V) (hv : v ∈ B) : t ≤ (B.filter (G.Adj v)).card := by
    let N := U.filter (G.Adj v)
    have hvU : v ∈ U := (mem_filter.mp hv).1
    have bound : t+1 ≤ N.card := minimum _ hvU
    have loss : (N.filter (fun z => ¬keep z)).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx z hz
      obtain ⟨hxN, hxdel⟩ := mem_filter.mp hx
      obtain ⟨hzN, hzdel⟩ := mem_filter.mp hz
      have hax : G.Adj a x := by by_contra h; exact hxdel (Or.inr h)
      have haz : G.Adj a z := by by_contra h; exact hzdel (Or.inr h)
      exact fixed_fiber_neighbor_unique G hC (outerU _ hvU) ⟨hca, hax⟩ ⟨hca, haz⟩
        (mem_filter.mp hxN).2 (mem_filter.mp hzN).2
    have eq : N.filter keep = B.filter (G.Adj v) := by
      ext z
      simp [N, B, and_assoc, and_left_comm, and_comm]
    have total := card_filter_add_card_filter_not (s := N) keep
    rw [eq] at total
    omega
  obtain ⟨f, Pf, root⟩ := rooted_path ht minB hyB
  let k := t+2
  let g (i : ℕ) := f (k-1-i)
  have P : PathIn B g k := reverse Pf
  have gy : g 0 = y := by simpa [g, k] using root
  have og (i : ℕ) (hi : i < k) : (g i ≠ c ∧ ¬G.Adj c (g i)) :=
    outerU _ (mem_filter.mp (P.1 i hi)).1
  let S := (range k).image (fun i => col (g i))
  let L := (G.neighborSet c).toFinset
  have lcard : L.card = Nat.card (G.neighborSet c) := by
    simp [L, Set.toFinset_card, Nat.card_eq_fintype_card]
  have scard : S.card ≤ k := (card_image_le).trans (by simp)
  have room : S.card < L.card := by dsimp [k] at scard; omega
  obtain ⟨b, hb, hbu⟩ := exists_mem_notMem_of_card_lt_card room
  have hb' : b ∈ (L : Set V) := hb
  rw [show (L : Set V) = G.neighborSet c from Set.coe_toFinset _] at hb'
  have hcb : G.Adj c b := hb'
  have unused (i : ℕ) (hi : i < k) : col (g i) ≠ b :=
    fun he => hbu (mem_image.mpr ⟨i, mem_range.mpr hi, he⟩)
  have hba : b ≠ a := by
    intro eq
    apply unused 0 (by dsimp [k]; omega)
    simpa [gy, a] using eq.symm
  have aclear (i : ℕ) (hi : 0 < i) (him : i < k) : ¬G.Adj a (g i) := by
    rcases (mem_filter.mp (P.1 i him)).2 with he | hn
    · have bad := P.2.1 i 0 him (by omega) (he.trans gy.symm)
      omega
    · exact hn
  have afresh (i : ℕ) (hi : i < k) : a ≠ g i := fun he => (og i hi).2 (he ▸ hca)
  have cfresh (i : ℕ) (hi : i < k) : c ≠ g i := (og i hi).1.symm
  have bfresh (i : ℕ) (hi : i < k) : b ≠ g i := fun he => (og i hi).2 (he ▸ hcb)
  have bclear (i : ℕ) (hi : i < k) : ¬G.Adj b (g i) :=
    fun he => unused i hi (only_parent (og i hi) ⟨hcb, he⟩)
  obtain ⟨q, Q⟩ := prepend_three P (a := a) (c := c) (b := b) hca hcb.symm hba
    (fun h => hT ⟨b,a,c,h,hca.symm,hcb⟩) (gy ▸ hay) afresh cfresh bfresh aclear
    (fun i hi => (og i hi).2) bclear
  exact OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1.le_path_of_fun
    G q (k+3) Q.2.1 Q.2.2

/-- Every nonempty induced part of the outer graph has a low-degree vertex. -/
theorem large_center_degenerate (c : V) (hT : (¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)) (hC : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    (hc : G.eccent c ≤ 2) (hp : 6 ≤ G.path)
    (hd : G.path - 1 ≤ Nat.card (G.neighborSet c)) (U : Finset V) (hU : U.Nonempty)
    (hout : ∀ v ∈ U, (v ≠ c ∧ ¬G.Adj c v)) :
    ∃ x ∈ U, Nat.card {v : V // v ∈ U ∧ G.Adj x v} ≤ G.path-4 := by
  classical
  by_contra! bad
  have hdeg (v : V) (hv : v ∈ U) : G.path-4+1 ≤ (U.filter (G.Adj v)).card := by
    have eq : Nat.card {x : V // x ∈ U ∧ G.Adj v x} = (U.filter (G.Adj v)).card := by
      let e : {x : V // x ∈ U ∧ G.Adj v x} ≃ ↥(U.filter (G.Adj v)) :=
        Equiv.subtypeEquivRight (fun _ => mem_filter.symm)
      exact (Nat.card_congr e).trans (Nat.card_eq_fintype_card.trans (Fintype.card_coe _))
    simpa only [← eq, Nat.succ_le_iff] using bad v hv
  have long := long_path_from_outer_core G c hT hC hc (by omega : 2 ≤ G.path-4)
    (by omega) U hU hout hdeg
  omega

/-- A center with at least p-1 branches has at most (p-4)s outer edges. -/
theorem large_center_outer_edges_le (c : V) (hT : (¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)) (hC : (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a))
    (hc : G.eccent c ≤ 2) (hp : 6 ≤ G.path)
    (hd : G.path - 1 ≤ Nat.card (G.neighborSet c)) :
    Nat.card (G.induce {v | (v ≠ c ∧ ¬G.Adj c v)}).edgeSet ≤
      (G.path-4) * Nat.card {v : V // (v ≠ c ∧ ¬G.Adj c v)} := by
  classical
  by_contra! bad
  let O : Set V := {v | (v ≠ c ∧ ¬G.Adj c v)}
  let A := O.toFinset
  have hA : (A : Set V) = O := Set.coe_toFinset O
  have hcar : A.card = Nat.card {v : V // (v ≠ c ∧ ¬G.Adj c v)} := by
    exact (Set.toFinset_card O).trans Nat.card_eq_fintype_card.symm
  have he : (G.path-4)*A.card < Nat.card (G.induce (A : Set V)).edgeSet := by
    rw [hA, hcar]
    exact bad
  obtain ⟨U, hne, hsub, hmin⟩ := exists_dense_core_of_edge_count G (G.path-4) A he
  have ho (v : V) (hv : v ∈ U) : (v ≠ c ∧ ¬G.Adj c v) := by
    have hx : v ∈ (A : Set V) := hsub hv
    rw [hA] at hx
    exact hx
  have long := long_path_from_outer_core G c hT hC hc (by omega : 2 ≤ G.path-4)
    (by omega) U hne ho hmin
  omega

end Graph133.CenterObstruction

namespace OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1_H2_R1_H4_R1_H1_R1

open SimpleGraph

/-- A minimum-degree center at the threshold must have more than d(d-1)
outer vertices whose outer degree is exactly d-1. -/
def H1 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α), G.Connected →
    (¬ ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∃ a b c d e : α, a ≠ c ∧ a ≠ d ∧ b ≠ d ∧ b ≠ e ∧ c ≠ e ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
    (¬ ∃ a b c : α, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    G.radius.toNat = 2 → 6 ≤ G.path →
    (∀ c, G.eccent c = G.radius → G.path - 2 ≤ Nat.card (G.neighborSet c)) →
    (∃ v, G.path < G.radius.toNat + G.indepNeighborsCard v) →
    (G.path - G.radius.toNat) * Fintype.card α < 2 * Nat.card G.edgeSet →
    (∃ c, G.eccent c = G.radius ∧ Nat.card (G.neighborSet c) = G.path - 2 ∧
      let d := Nat.card (G.neighborSet c)
      let O : Set α := {x | x ≠ c ∧ ¬G.Adj c x}
      d * (d - 1) < Nat.card {x : O // Nat.card ((G.induce O).neighborSet x) = d-1}) →
    (G.radius.toNat : ℝ) + G.l ≤ (G.path : ℝ)

/-- In the other case every center has a larger first layer. Its outer
graph is (p-4)-degenerate, and its outer layer exceeds the inner one by
the quantitative margin below. -/
def H2 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α), G.Connected →
    (¬ ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∃ a b c d e : α, a ≠ c ∧ a ≠ d ∧ b ≠ d ∧ b ≠ e ∧ c ≠ e ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
    (¬ ∃ a b c : α, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    G.radius.toNat = 2 → 6 ≤ G.path →
    (∀ c, G.eccent c = G.radius → G.path - 2 ≤ Nat.card (G.neighborSet c)) →
    (∃ v, G.path < G.radius.toNat + G.indepNeighborsCard v) →
    (G.path - G.radius.toNat) * Fintype.card α < 2 * Nat.card G.edgeSet →
    (∀ c, G.eccent c = G.radius →
      let d := Nat.card (G.neighborSet c)
      let t := G.path - 4
      G.path-1 ≤ d ∧ t*(d+1)+2 < t * Nat.card {x : α // x ≠ c ∧ ¬G.Adj c x} ∧
      ∀ U : Finset α, U.Nonempty → (∀ v ∈ U, v ≠ c ∧ ¬G.Adj c v) →
        ∃ x ∈ U, Nat.card {v : α // v ∈ U ∧ G.Adj x v} ≤ t) →
    (G.radius.toNat : ℝ) + G.l ≤ (G.path : ℝ)

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 α _ _ _ G hconn hC h5 hT hr hp hcen hv hdense
  classical
  have hr' : G.radius = 2 := (ENat.toNat_eq_iff (by decide : (2 : ℕ) ≠ 0)).mp hr
  have at_center {c : α} (hc : G.eccent c = G.radius) : G.eccent c ≤ 2 := by rw [hc, hr']
  by_cases eq_center : ∃ c, G.eccent c = G.radius ∧ Nat.card (G.neighborSet c) = G.path-2
  · obtain ⟨c, hc, hd⟩ := eq_center
    apply h1 G hconn hC h5 hT hr hp hcen hv hdense
    refine ⟨c, hc, hd, ?_⟩
    apply OMAGraph133RadiusLayers.dense_center_saturated_card_gt G c hT hC (at_center hc)
    · omega
    · rw [hd]
      simpa only [hr] using hdense
  · apply h2 G hconn hC h5 hT hr hp hcen hv hdense
    intro c hc
    let d := Nat.card (G.neighborSet c)
    let s := Nat.card {x : α // x ≠ c ∧ ¬G.Adj c x}
    let t := G.path-4
    let e := Nat.card (G.induce {x | x ≠ c ∧ ¬G.Adj c x}).edgeSet
    have leC := hcen c hc
    have neC : d ≠ G.path-2 := fun he => eq_center ⟨c, hc, he⟩
    have high : G.path-1 ≤ d := by dsimp [d] at *; omega
    have edgeBound : e ≤ t*s :=
      Graph133.CenterObstruction.large_center_outer_edges_le G c hT hC (at_center hc) hp high
    have n_eq : Fintype.card α = 1+d+s := OMAGraph133RadiusLayers.center_layer_card_count G c
    have m_eq : Nat.card G.edgeSet = d+s+e := by
      have h := OMAGraph133RadiusLayers.edge_count_eq G c hT hC (at_center hc)
      change Nat.card G.edgeSet = Fintype.card α-1+e at h
      omega
    have gap : G.path-G.radius.toNat = t+2 := by dsimp [t]; omega
    have strict := hdense
    rw [gap, n_eq, m_eq] at strict
    have expand : (t+2)*(1+d+s) = t*(d+1)+t*s+2*(1+d+s) := by ring
    rw [expand] at strict
    refine ⟨high, ?_, ?_⟩
    · change t*(d+1)+2 < t*s
      omega
    · intro U hU hout
      exact Graph133.CenterObstruction.large_center_degenerate G c hT hC (at_center hc) hp high
        U hU hout

end OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1_H2_R1_H4_R1_H1_R1
