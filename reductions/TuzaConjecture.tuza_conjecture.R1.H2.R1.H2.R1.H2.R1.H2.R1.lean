import OMAReductions.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Reduction of step TuzaConjecture.tuza_conjecture.R1.H2.R1.H2.R1.H2.R1.H2 (Tuza's bound for the
graphs with `ν = 4`, no drop, and a triangle `a b c` with distinct further apexes `x` on `ab`,
`y` on `ac`, `z` on `bc`).

Call `a b x`, `a c y`, `b c z` the petals; they are pairwise edge-disjoint. Call `ax`, `bx`, `ay`,
`cy`, `bz`, `cz` the outer edges.

* `drop_of_cover`: if `S` is a set of pairwise edge-disjoint triangles and every triangle sharing
  an edge with a member of `S` contains an edge of `F`, then deleting `F` lowers `ν` by at least
  the size of `S`. With `|F| ≤ 2 |S|` and `|S| < ν` that is a drop.
* `crossing`: split the six vertices `a b c x y z` into two triples `P`, `Q`. The six pairs inside
  `P` and inside `Q` meet every triangle inside the six vertices, and every petal edge inside `P`
  or inside `Q` with any third vertex. So unless some petal edge with one end in `P` and the other
  in `Q` has a common neighbour of its ends outside the six vertices, these six pairs and the
  three petals are a drop with `k = 3`.

* `no_K5`: the graph contains no `K5`. For two vertices `α`, `β` of a `K5` delete `αβ` and the
  triangle on its other three vertices. With no drop, three pairwise edge-disjoint triangles are
  left, and two more triangles of the `K5` join them unless they use, with third vertices outside,
  two edges at `α` or two at `β` (`strong_cherry`). Three such triangles on a path of the `K5`
  give five edge-disjoint triangles (`path_false`), and the two facts contradict each other
  (`cherry_false`).

With `P = a b c` the petal edges between `P` and `Q` are the outer edges. In a graph with no drop
some outer edge therefore has a common neighbour `w` of its ends outside the six vertices. After
relabelling, the edge is `ax`, and the step follows from the bound for the graphs with no `K5` in
two cases:

* `H1`: the bound when `w` is also adjacent to `b`, the third vertex of the petal `a b x`;
* `H2`: the bound when `w` is not adjacent to `b`.

Credit: @UrielSC26
-/

namespace OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1

open TuzaConjecture

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), trianglePackingNumber G = 4 →
    (∀ (k : ℕ) (F : Finset (Sym2 V)), 1 ≤ k → k < trianglePackingNumber G → F.card ≤ 2 * k →
      trianglePackingNumber G < trianglePackingNumber (G.deleteEdges (F : Set (Sym2 V))) + k) →
    (∀ B : Finset V, ¬ G.IsNClique 5 B) →
    (∃ a b c x y z w : V, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧ G.Adj a x ∧ G.Adj b x ∧
      G.Adj a y ∧ G.Adj c y ∧ G.Adj b z ∧ G.Adj c z ∧
      x ≠ c ∧ y ≠ b ∧ z ≠ a ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      w ≠ b ∧ w ≠ c ∧ w ≠ y ∧ w ≠ z ∧ G.Adj w a ∧ G.Adj w x ∧ G.Adj w b) →
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), trianglePackingNumber G = 4 →
    (∀ (k : ℕ) (F : Finset (Sym2 V)), 1 ≤ k → k < trianglePackingNumber G → F.card ≤ 2 * k →
      trianglePackingNumber G < trianglePackingNumber (G.deleteEdges (F : Set (Sym2 V))) + k) →
    (∀ B : Finset V, ¬ G.IsNClique 5 B) →
    (∃ a b c x y z w : V, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧ G.Adj a x ∧ G.Adj b x ∧
      G.Adj a y ∧ G.Adj c y ∧ G.Adj b z ∧ G.Adj c z ∧
      x ≠ c ∧ y ≠ b ∧ z ≠ a ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      w ≠ b ∧ w ≠ c ∧ w ≠ y ∧ w ≠ z ∧ G.Adj w a ∧ G.Adj w x ∧ ¬ G.Adj w b) →
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G

section finset

variable {V : Type} [DecidableEq V]

lemma two_of {t : Finset V} {p q r : V} (h : 2 ≤ (t ∩ {p, q, r}).card) :
    (p ∈ t ∧ q ∈ t) ∨ (p ∈ t ∧ r ∈ t) ∨ (q ∈ t ∧ r ∈ t) := by
  by_contra hc
  simp only [not_or, not_and] at hc
  obtain ⟨c1, c2, c3⟩ := hc
  have : (t ∩ {p, q, r}).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun u hu w hw => ?_
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hu hw
    rcases hu with ⟨hut, rfl | rfl | rfl⟩ <;> rcases hw with ⟨hwt, rfl | rfl | rfl⟩ <;>
      first
      | rfl
      | exact absurd hwt (c1 hut)
      | exact absurd hut (c1 hwt)
      | exact absurd hwt (c2 hut)
      | exact absurd hut (c2 hwt)
      | exact absurd hwt (c3 hut)
      | exact absurd hut (c3 hwt)
  omega

lemma third {t : Finset V} (ht : t.card = 3) {p q : V} (pq : p ≠ q) :
    ∃ x ∈ t, x ≠ p ∧ x ≠ q := by
  by_contra hno
  have hsub : t ⊆ {p, q} := fun y hy => by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hy'
    simp only [not_or] at hy'
    exact hno ⟨y, hy, hy'.1, hy'.2⟩
  have := Finset.card_le_card hsub
  rw [ht, Finset.card_pair pq] at this
  omega

end finset

section packing

variable {V : Type} [Fintype V]

lemma bdd (G : SimpleGraph V) :
    BddAbove {n | ∃ T : Set (Finset V), IsTrianglePacking G T ∧ T.ncard = n} :=
  ⟨Nat.card (Finset V), fun _ ⟨T, _, hT⟩ => hT ▸ Set.ncard_le_card T⟩

lemma packing_le (G : SimpleGraph V) {T : Set (Finset V)} (h : IsTrianglePacking G T) :
    T.ncard ≤ trianglePackingNumber G :=
  le_csSup (bdd G) ⟨T, h, rfl⟩

lemma exists_packing (G : SimpleGraph V) :
    ∃ T : Set (Finset V), IsTrianglePacking G T ∧ T.ncard = trianglePackingNumber G := by
  have hne : {n | ∃ T : Set (Finset V), IsTrianglePacking G T ∧ T.ncard = n}.Nonempty :=
    ⟨0, ∅, ⟨fun t ht => absurd ht (Set.notMem_empty t),
      fun t ht => absurd ht (Set.notMem_empty t)⟩, Set.ncard_empty _⟩
  exact Nat.sSup_mem hne (bdd G)

/-- If every triangle sharing an edge with a member of the packing `S` contains an edge of `F`,
deleting `F` lowers `ν` by at least the size of `S`: a maximum packing of the rest has no triangle
sharing an edge with a member of `S`, so it stays a packing after adding `S`. -/
lemma drop_of_cover (G : SimpleGraph V) {S : Set (Finset V)} (hS : IsTrianglePacking G S)
    (F : Finset (Sym2 V))
    (hcov : ∀ t : Finset V, G.IsNClique 3 t → ∀ T ∈ S, 2 ≤ ((t : Set V) ∩ (T : Set V)).ncard →
      ∃ u ∈ t, ∃ v ∈ t, u ≠ v ∧ s(u, v) ∈ F) :
    trianglePackingNumber (G.deleteEdges (F : Set (Sym2 V))) + S.ncard ≤
      trianglePackingNumber G := by
  have hle : G.deleteEdges (F : Set (Sym2 V)) ≤ G := SimpleGraph.deleteEdges_le _
  obtain ⟨P, hP, hPc⟩ := exists_packing (G.deleteEdges (F : Set (Sym2 V)))
  have key : ∀ T' ∈ P, ∀ T ∈ S, ((T' : Set V) ∩ (T : Set V)).ncard ≤ 1 := by
    intro T' hT' T hT
    by_contra hlt
    obtain ⟨u, hu, v, hv, huv, huvF⟩ := hcov T' ((hP.1 T' hT').mono hle) T hT (by omega)
    have hadj := (hP.1 T' hT').1 (Finset.mem_coe.2 hu) (Finset.mem_coe.2 hv) huv
    rw [SimpleGraph.deleteEdges_adj] at hadj
    exact hadj.2 (Finset.mem_coe.2 huvF)
  have hdisj : Disjoint P S := by
    rw [Set.disjoint_left]
    intro T hTP hTS
    have h := key T hTP T hTS
    rw [Set.inter_self, Set.ncard_coe_finset, (hS.1 T hTS).card_eq] at h
    omega
  have hpack : IsTrianglePacking G (P ∪ S) := by
    refine ⟨?_, ?_⟩
    · rintro u (hu | hu)
      · exact (hP.1 u hu).mono hle
      · exact hS.1 u hu
    · rintro u1 (h1 | h1) u2 (h2 | h2) hne
      · exact hP.2 u1 h1 u2 h2 hne
      · exact key u1 h1 u2 h2
      · rw [Set.inter_comm]
        exact key u2 h2 u1 h1
      · exact hS.2 u1 h1 u2 h2 hne
  have hcount := packing_le G hpack
  rw [Set.ncard_union_eq hdisj (Set.toFinite P) (Set.toFinite S)] at hcount
  omega

/-- The three petals of a triangle `a b c` with distinct further apexes `x`, `y`, `z` are three
pairwise edge-disjoint triangles. -/
lemma petals_packing [DecidableEq V] (G : SimpleGraph V) {a b c x y z : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) (hax : G.Adj a x) (hbx : G.Adj b x)
    (hay : G.Adj a y) (hcy : G.Adj c y) (hbz : G.Adj b z) (hcz : G.Adj c z)
    (n1 : x ≠ c) (n2 : y ≠ b) (n3 : z ≠ a) (n4 : x ≠ y) (n5 : x ≠ z) (n6 : y ≠ z) :
    IsTrianglePacking G ({{a, b, x}, {a, c, y}, {b, c, z}} : Set (Finset V)) ∧
      ({{a, b, x}, {a, c, y}, {b, c, z}} : Set (Finset V)).ncard = 3 := by
  have nab := hab.ne
  have nac := hac.ne
  have nbc := hbc.ne
  have nax := hax.ne
  have nbx := hbx.ne
  have nay := hay.ne
  have ncy := hcy.ne
  have nbz := hbz.ne
  have ncz := hcz.ne
  have T1 : G.IsNClique 3 {a, b, x} := SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hax, hbx⟩
  have T2 : G.IsNClique 3 {a, c, y} := SimpleGraph.is3Clique_triple_iff.mpr ⟨hac, hay, hcy⟩
  have T3 : G.IsNClique 3 {b, c, z} := SimpleGraph.is3Clique_triple_iff.mpr ⟨hbc, hbz, hcz⟩
  have i12 : (({a, b, x} : Finset V) ∩ {a, c, y}).card ≤ 1 := by
    refine le_trans (Finset.card_le_card (t := {a}) ?_) (by simp)
    intro v hv
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    grind
  have i13 : (({a, b, x} : Finset V) ∩ {b, c, z}).card ≤ 1 := by
    refine le_trans (Finset.card_le_card (t := {b}) ?_) (by simp)
    intro v hv
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    grind
  have i23 : (({a, c, y} : Finset V) ∩ {b, c, z}).card ≤ 1 := by
    refine le_trans (Finset.card_le_card (t := {c}) ?_) (by simp)
    intro v hv
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    grind
  have d12 : ({a, b, x} : Finset V) ≠ {a, c, y} := by
    intro h
    rw [h, Finset.inter_self, T2.card_eq] at i12
    omega
  have d13 : ({a, b, x} : Finset V) ≠ {b, c, z} := by
    intro h
    rw [h, Finset.inter_self, T3.card_eq] at i13
    omega
  have d23 : ({a, c, y} : Finset V) ≠ {b, c, z} := by
    intro h
    rw [h, Finset.inter_self, T3.card_eq] at i23
    omega
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro u (rfl | rfl | rfl)
    · exact T1
    · exact T2
    · exact T3
  · rintro u1 (rfl | rfl | rfl) u2 (rfl | rfl | rfl) hne
    · exact absurd rfl hne
    · rw [← Finset.coe_inter, Set.ncard_coe_finset]
      exact i12
    · rw [← Finset.coe_inter, Set.ncard_coe_finset]
      exact i13
    · rw [← Finset.coe_inter, Set.ncard_coe_finset, Finset.inter_comm]
      exact i12
    · exact absurd rfl hne
    · rw [← Finset.coe_inter, Set.ncard_coe_finset]
      exact i23
    · rw [← Finset.coe_inter, Set.ncard_coe_finset, Finset.inter_comm]
      exact i13
    · rw [← Finset.coe_inter, Set.ncard_coe_finset, Finset.inter_comm]
      exact i23
    · exact absurd rfl hne
  · have m1 : ({a, b, x} : Finset V) ∉ ({{a, c, y}, {b, c, z}} : Set (Finset V)) := by
      rintro (h | h)
      · exact d12 h
      · exact d13 h
    rw [Set.ncard_insert_of_notMem m1 (Set.toFinite _), Set.ncard_pair d23]

end packing

section union

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- A packing of a subgraph and a packing of the graph whose triangles pairwise share at most one
vertex form a packing together. -/
lemma packing_union {G' G : SimpleGraph V} (hle : G' ≤ G) {P S : Set (Finset V)}
    (hP : IsTrianglePacking G' P) (hS : IsTrianglePacking G S)
    (key : ∀ T' ∈ P, ∀ T ∈ S, ((T' : Set V) ∩ (T : Set V)).ncard ≤ 1) :
    P.ncard + S.ncard ≤ trianglePackingNumber G := by
  have hdisj : Disjoint P S := by
    rw [Set.disjoint_left]
    intro T hTP hTS
    have h := key T hTP T hTS
    rw [Set.inter_self, Set.ncard_coe_finset, (hS.1 T hTS).card_eq] at h
    omega
  have hpack : IsTrianglePacking G (P ∪ S) := by
    refine ⟨?_, ?_⟩
    · rintro u (hu | hu)
      · exact (hP.1 u hu).mono hle
      · exact hS.1 u hu
    · rintro u1 (h1 | h1) u2 (h2 | h2) hne
      · exact hP.2 u1 h1 u2 h2 hne
      · exact key u1 h1 u2 h2
      · rw [Set.inter_comm]
        exact key u2 h2 u1 h1
      · exact hS.2 u1 h1 u2 h2 hne
  have hcount := packing_le G hpack
  rw [Set.ncard_union_eq hdisj (Set.toFinite P) (Set.toFinite S)] at hcount
  exact hcount

omit [Fintype V] in
lemma pair_packing (G : SimpleGraph V) {T1 T2 : Finset V} (h1 : G.IsNClique 3 T1)
    (h2 : G.IsNClique 3 T2) (h12 : (T1 ∩ T2).card ≤ 1) :
    IsTrianglePacking G ({T1, T2} : Set (Finset V)) ∧ ({T1, T2} : Set (Finset V)).ncard = 2 := by
  have d12 : T1 ≠ T2 := by
    intro h
    rw [h, Finset.inter_self, h2.card_eq] at h12
    omega
  refine ⟨⟨?_, ?_⟩, Set.ncard_pair d12⟩
  · intro u hu
    rcases hu with hu | hu
    · rw [hu]
      exact h1
    · rw [hu]
      exact h2
  · intro u1 hu1 u2 hu2 hne
    rw [← Finset.coe_inter, Set.ncard_coe_finset]
    rcases hu1 with hu1 | hu1 <;> rcases hu2 with hu2 | hu2 <;> rw [hu1, hu2]
    · exact absurd (hu1.trans hu2.symm) hne
    · exact h12
    · rw [Finset.inter_comm]
      exact h12
    · exact absurd (hu1.trans hu2.symm) hne

lemma triple_packing (G : SimpleGraph V) {T1 T2 T3 : Finset V} (h1 : G.IsNClique 3 T1)
    (h2 : G.IsNClique 3 T2) (h3 : G.IsNClique 3 T3) (h12 : (T1 ∩ T2).card ≤ 1)
    (h13 : (T1 ∩ T3).card ≤ 1) (h23 : (T2 ∩ T3).card ≤ 1) :
    IsTrianglePacking G ({T1, T2, T3} : Set (Finset V)) ∧
      ({T1, T2, T3} : Set (Finset V)).ncard = 3 := by
  have d12 : T1 ≠ T2 := by
    intro h
    rw [h, Finset.inter_self, h2.card_eq] at h12
    omega
  have d13 : T1 ≠ T3 := by
    intro h
    rw [h, Finset.inter_self, h3.card_eq] at h13
    omega
  have d23 : T2 ≠ T3 := by
    intro h
    rw [h, Finset.inter_self, h3.card_eq] at h23
    omega
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro u hu
    rcases hu with hu | hu | hu <;> rw [hu] <;> assumption
  · intro u1 hu1 u2 hu2 hne
    rw [← Finset.coe_inter, Set.ncard_coe_finset]
    rcases hu1 with hu1 | hu1 | hu1 <;> rcases hu2 with hu2 | hu2 | hu2 <;> rw [hu1, hu2]
    · exact absurd (hu1.trans hu2.symm) hne
    · exact h12
    · exact h13
    · rw [Finset.inter_comm]
      exact h12
    · exact absurd (hu1.trans hu2.symm) hne
    · exact h23
    · rw [Finset.inter_comm]
      exact h13
    · rw [Finset.inter_comm]
      exact h23
    · exact absurd (hu1.trans hu2.symm) hne
  · have m1 : T1 ∉ ({T2, T3} : Set (Finset V)) := by
      rintro (h | h)
      · exact d12 h
      · exact d13 h
    rw [Set.ncard_insert_of_notMem m1 (Set.toFinite _), Set.ncard_pair d23]

omit [Fintype V] in
lemma inter_le_one {a1 b1 c1 a2 b2 c2 : V}
    (h : ∀ p q : V, (p = a1 ∨ p = b1 ∨ p = c1) → (p = a2 ∨ p = b2 ∨ p = c2) →
      (q = a1 ∨ q = b1 ∨ q = c1) → (q = a2 ∨ q = b2 ∨ q = c2) → p = q) :
    (({a1, b1, c1} : Finset V) ∩ {a2, b2, c2}).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun p hp q hq => ?_
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hp hq
  exact h p q hp.1 hp.2 hq.1 hq.2

omit [Fintype V] in
lemma two_common {t t' : Finset V} {p q : V} (hp : p ∈ t) (hq : q ∈ t) (hp' : p ∈ t')
    (hq' : q ∈ t') (hne : p ≠ q) : 2 ≤ (t ∩ t').card := by
  have hsub : ({p, q} : Finset V) ⊆ t ∩ t' := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Finset.mem_inter.2 ⟨hp, hp'⟩
    · exact Finset.mem_inter.2 ⟨hq, hq'⟩
  have := Finset.card_le_card hsub
  rwa [Finset.card_pair hne] at this

omit [Fintype V] in
/-- The three vertices of a five-set other than two given ones. -/
lemma rest_three {B : Finset V} (hB5 : B.card = 5) {α β : V} (hα : α ∈ B) (hβ : β ∈ B)
    (nαβ : α ≠ β) :
    ∃ γ δ ε : V, γ ∈ B ∧ δ ∈ B ∧ ε ∈ B ∧ γ ≠ δ ∧ γ ≠ ε ∧ δ ≠ ε ∧ γ ≠ α ∧ γ ≠ β ∧ δ ≠ α ∧
      δ ≠ β ∧ ε ≠ α ∧ ε ≠ β ∧ ∀ v ∈ B, v = α ∨ v = β ∨ v = γ ∨ v = δ ∨ v = ε := by
  have hsub : ({α, β} : Finset V) ⊆ B := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> assumption
  have h3 : (B \ {α, β}).card = 3 := by
    have h := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_pair nαβ, hB5] at h
    omega
  obtain ⟨γ, δ, ε, nγδ, nγε, nδε, hEq⟩ := Finset.card_eq_three.mp h3
  have mem : ∀ v, v ∈ B \ {α, β} ↔ v = γ ∨ v = δ ∨ v = ε := by
    intro v
    rw [hEq]
    simp only [Finset.mem_insert, Finset.mem_singleton]
  have hγ := (mem γ).mpr (Or.inl rfl)
  have hδ := (mem δ).mpr (Or.inr (Or.inl rfl))
  have hε := (mem ε).mpr (Or.inr (Or.inr rfl))
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hγ hδ hε
  refine ⟨γ, δ, ε, hγ.1, hδ.1, hε.1, nγδ, nγε, nδε, hγ.2.1, hγ.2.2, hδ.2.1, hδ.2.2, hε.2.1,
    hε.2.2, ?_⟩
  intro v hv
  by_cases hvα : v = α
  · exact Or.inl hvα
  by_cases hvβ : v = β
  · exact Or.inr (Or.inl hvβ)
  have hmem : v ∈ B \ {α, β} := by
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hv, hvα, hvβ⟩
  rcases (mem v).mp hmem with h | h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

omit [Fintype V] in
/-- The two vertices of a five-set other than three given ones. -/
lemma rest_two {B : Finset V} (hB5 : B.card = 5) {α γ δ : V} (hα : α ∈ B) (hγ : γ ∈ B)
    (hδ : δ ∈ B) (nαγ : α ≠ γ) (nαδ : α ≠ δ) (nγδ : γ ≠ δ) :
    ∃ β ε : V, β ∈ B ∧ ε ∈ B ∧ β ≠ ε ∧ β ≠ α ∧ β ≠ γ ∧ β ≠ δ ∧ ε ≠ α ∧ ε ≠ γ ∧ ε ≠ δ ∧
      ∀ v ∈ B, v = α ∨ v = γ ∨ v = δ ∨ v = β ∨ v = ε := by
  have hsub : ({α, γ, δ} : Finset V) ⊆ B := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have h2 : (B \ {α, γ, δ}).card = 2 := by
    have h := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_eq_three.mpr ⟨α, γ, δ, nαγ, nαδ, nγδ, rfl⟩, hB5] at h
    omega
  obtain ⟨β, ε, nβε, hEq⟩ := Finset.card_eq_two.mp h2
  have mem : ∀ v, v ∈ B \ {α, γ, δ} ↔ v = β ∨ v = ε := by
    intro v
    rw [hEq]
    simp only [Finset.mem_insert, Finset.mem_singleton]
  have hβ := (mem β).mpr (Or.inl rfl)
  have hε := (mem ε).mpr (Or.inr rfl)
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hβ hε
  refine ⟨β, ε, hβ.1, hε.1, nβε, hβ.2.1, hβ.2.2.1, hβ.2.2.2, hε.2.1, hε.2.2.1, hε.2.2.2, ?_⟩
  intro v hv
  by_cases hvα : v = α
  · exact Or.inl hvα
  by_cases hvγ : v = γ
  · exact Or.inr (Or.inl hvγ)
  by_cases hvδ : v = δ
  · exact Or.inr (Or.inr (Or.inl hvδ))
  have hmem : v ∈ B \ {α, γ, δ} := by
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hv, hvα, hvγ, hvδ⟩
  rcases (mem v).mp hmem with h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

end union

section block

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Outside triangles on the three edges of a path `p1 p2 p3 p4` of a `K5`, the middle one
edge-disjoint from the other two, give five pairwise edge-disjoint triangles. -/
lemma path_false (G : SimpleGraph V) (hν : trianglePackingNumber G = 4) {B : Finset V}
    (hB : G.IsNClique 5 B) {p1 p2 p3 p4 p5 u1 u2 u3 : V}
    (h1 : p1 ∈ B) (h2 : p2 ∈ B) (h3 : p3 ∈ B) (h4 : p4 ∈ B) (h5 : p5 ∈ B)
    (n12 : p1 ≠ p2) (n13 : p1 ≠ p3) (n14 : p1 ≠ p4) (n15 : p1 ≠ p5) (n23 : p2 ≠ p3)
    (n24 : p2 ≠ p4) (n25 : p2 ≠ p5) (n34 : p3 ≠ p4) (n35 : p3 ≠ p5) (n45 : p4 ≠ p5)
    (o1 : u1 ∉ B) (o2 : u2 ∉ B) (o3 : u3 ∉ B) (m12 : u1 ≠ u2) (m23 : u2 ≠ u3)
    (a11 : G.Adj u1 p1) (a12 : G.Adj u1 p2) (a22 : G.Adj u2 p2) (a23 : G.Adj u2 p3)
    (a33 : G.Adj u3 p3) (a34 : G.Adj u3 p4) : False := by
  have adj : ∀ {u v : V}, u ∈ B → v ∈ B → u ≠ v → G.Adj u v := fun hu hv huv =>
    hB.1 (Finset.mem_coe.2 hu) (Finset.mem_coe.2 hv) huv
  have e1 : ∀ v ∈ B, u1 ≠ v := fun v hv h => o1 (h ▸ hv)
  have e2 : ∀ v ∈ B, u2 ≠ v := fun v hv h => o2 (h ▸ hv)
  have e3 : ∀ v ∈ B, u3 ≠ v := fun v hv h => o3 (h ▸ hv)
  have e11 := e1 p1 h1
  have e12 := e1 p2 h2
  have e13 := e1 p3 h3
  have e14 := e1 p4 h4
  have e15 := e1 p5 h5
  have e21 := e2 p1 h1
  have e22 := e2 p2 h2
  have e23 := e2 p3 h3
  have e24 := e2 p4 h4
  have e25 := e2 p5 h5
  have e31 := e3 p1 h1
  have e32 := e3 p2 h2
  have e33 := e3 p3 h3
  have e34 := e3 p4 h4
  have e35 := e3 p5 h5
  have T1 : G.IsNClique 3 {p1, p2, u1} :=
    SimpleGraph.is3Clique_triple_iff.mpr ⟨adj h1 h2 n12, a11.symm, a12.symm⟩
  have T2 : G.IsNClique 3 {p2, p3, u2} :=
    SimpleGraph.is3Clique_triple_iff.mpr ⟨adj h2 h3 n23, a22.symm, a23.symm⟩
  have T3 : G.IsNClique 3 {p3, p4, u3} :=
    SimpleGraph.is3Clique_triple_iff.mpr ⟨adj h3 h4 n34, a33.symm, a34.symm⟩
  have T4 : G.IsNClique 3 {p1, p3, p5} :=
    SimpleGraph.is3Clique_triple_iff.mpr ⟨adj h1 h3 n13, adj h1 h5 n15, adj h3 h5 n35⟩
  have T5 : G.IsNClique 3 {p2, p4, p5} :=
    SimpleGraph.is3Clique_triple_iff.mpr ⟨adj h2 h4 n24, adj h2 h5 n25, adj h4 h5 n45⟩
  have i12 : (({p1, p2, u1} : Finset V) ∩ {p2, p3, u2}).card ≤ 1 := inter_le_one (by grind)
  have i13 : (({p1, p2, u1} : Finset V) ∩ {p3, p4, u3}).card ≤ 1 := inter_le_one (by grind)
  have i23 : (({p2, p3, u2} : Finset V) ∩ {p3, p4, u3}).card ≤ 1 := inter_le_one (by grind)
  have i45 : (({p1, p3, p5} : Finset V) ∩ {p2, p4, p5}).card ≤ 1 := inter_le_one (by grind)
  have i14 : (({p1, p2, u1} : Finset V) ∩ {p1, p3, p5}).card ≤ 1 := inter_le_one (by grind)
  have i15 : (({p1, p2, u1} : Finset V) ∩ {p2, p4, p5}).card ≤ 1 := inter_le_one (by grind)
  have i24 : (({p2, p3, u2} : Finset V) ∩ {p1, p3, p5}).card ≤ 1 := inter_le_one (by grind)
  have i25 : (({p2, p3, u2} : Finset V) ∩ {p2, p4, p5}).card ≤ 1 := inter_le_one (by grind)
  have i34 : (({p3, p4, u3} : Finset V) ∩ {p1, p3, p5}).card ≤ 1 := inter_le_one (by grind)
  have i35 : (({p3, p4, u3} : Finset V) ∩ {p2, p4, p5}).card ≤ 1 := inter_le_one (by grind)
  obtain ⟨hP, hP3⟩ := triple_packing G T1 T2 T3 i12 i13 i23
  obtain ⟨hS, hS2⟩ := pair_packing G T4 T5 i45
  have key : ∀ T' ∈ ({{p1, p2, u1}, {p2, p3, u2}, {p3, p4, u3}} : Set (Finset V)),
      ∀ T ∈ ({{p1, p3, p5}, {p2, p4, p5}} : Set (Finset V)),
      ((T' : Set V) ∩ (T : Set V)).ncard ≤ 1 := by
    intro T' hT' T hT
    rw [← Finset.coe_inter, Set.ncard_coe_finset]
    rcases hT' with h | h | h <;> rcases hT with h' | h' <;> rw [h, h'] <;> assumption
  have h := packing_union (le_refl G) hP hS key
  omega

/-- Two more triangles of a `K5` join a packing of a subgraph when no triangle of the packing
contains two of `x`, `x'`, `x''`, or both `α` and `β`, or `x` together with `α` or `β`. -/
lemma k5_extend {G' G : SimpleGraph V} (hle : G' ≤ G) {B : Finset V} (hB : G.IsNClique 5 B)
    {α β x x' x'' : V} (hα : α ∈ B) (hβ : β ∈ B) (hx : x ∈ B) (hx' : x' ∈ B) (hx'' : x'' ∈ B)
    (nαβ : α ≠ β) (nαx : α ≠ x) (nβx : β ≠ x) (nxx' : x ≠ x') (nxx'' : x ≠ x'')
    (nx'x'' : x' ≠ x'') (nαx' : α ≠ x') (nαx'' : α ≠ x'') (nβx' : β ≠ x') (nβx'' : β ≠ x'')
    {P : Set (Finset V)} (hP : IsTrianglePacking G' P)
    (f0 : ∀ T' ∈ P, ¬ (α ∈ T' ∧ β ∈ T')) (f1 : ∀ T' ∈ P, ¬ (x ∈ T' ∧ x' ∈ T'))
    (f2 : ∀ T' ∈ P, ¬ (x ∈ T' ∧ x'' ∈ T')) (f3 : ∀ T' ∈ P, ¬ (x' ∈ T' ∧ x'' ∈ T'))
    (gα : ∀ T' ∈ P, ¬ (α ∈ T' ∧ x ∈ T')) (gβ : ∀ T' ∈ P, ¬ (β ∈ T' ∧ x ∈ T')) :
    P.ncard + 2 ≤ trianglePackingNumber G := by
  have adj : ∀ {u v : V}, u ∈ B → v ∈ B → u ≠ v → G.Adj u v := fun hu hv huv =>
    hB.1 (Finset.mem_coe.2 hu) (Finset.mem_coe.2 hv) huv
  have R1 : G.IsNClique 3 {α, β, x} :=
    SimpleGraph.is3Clique_triple_iff.mpr ⟨adj hα hβ nαβ, adj hα hx nαx, adj hβ hx nβx⟩
  have R2 : G.IsNClique 3 {x, x', x''} :=
    SimpleGraph.is3Clique_triple_iff.mpr ⟨adj hx hx' nxx', adj hx hx'' nxx'', adj hx' hx'' nx'x''⟩
  obtain ⟨hS, hS2⟩ := pair_packing G R1 R2 (inter_le_one (by grind))
  have key : ∀ T' ∈ P, ∀ T ∈ ({{α, β, x}, {x, x', x''}} : Set (Finset V)),
      ((T' : Set V) ∩ (T : Set V)).ncard ≤ 1 := by
    intro T' hT' T hT
    by_contra hlt
    rw [← Finset.coe_inter, Set.ncard_coe_finset] at hlt
    rcases hT with h | h
    · rw [h] at hlt
      rcases two_of (by omega : 2 ≤ (T' ∩ ({α, β, x} : Finset V)).card) with h' | h' | h'
      · exact f0 T' hT' h'
      · exact gα T' hT' h'
      · exact gβ T' hT' h'
    · rw [h] at hlt
      rcases two_of (by omega : 2 ≤ (T' ∩ ({x, x', x''} : Finset V)).card) with h' | h' | h'
      · exact f1 T' hT' h'
      · exact f2 T' hT' h'
      · exact f3 T' hT' h'
  have h := packing_union hle hP hS key
  omega

omit [Fintype V] in
/-- From triangles of a packing through `cx`, `cx'` and through `dx''` or `cx''`, whose third
vertices lie outside `B`: the outside vertices, with the inequalities that edge-disjointness
forces. -/
lemma cherry_of_bad {G' G : SimpleGraph V} {B : Finset V} {P : Set (Finset V)}
    (hP : IsTrianglePacking G' P) {α β γ δ ε : V} (hα : α ∈ B) (hβ : β ∈ B)
    (out : ∀ T' ∈ P, ∀ c x : V, (c = α ∨ c = β) → (x = γ ∨ x = δ ∨ x = ε) → c ∈ T' → x ∈ T' →
      ∃ w ∈ T', w ∉ B ∧ G.Adj w c ∧ G.Adj w x)
    (nopair : ∀ T' ∈ P, ∀ x x' : V, (x = γ ∨ x = δ ∨ x = ε) → (x' = γ ∨ x' = δ ∨ x' = ε) →
      x ≠ x' → ¬ (x ∈ T' ∧ x' ∈ T'))
    {c d x x' x'' : V} (hcd : (c = α ∧ d = β) ∨ (c = β ∧ d = α))
    (hx : x = γ ∨ x = δ ∨ x = ε) (hx' : x' = γ ∨ x' = δ ∨ x' = ε)
    (hx'' : x'' = γ ∨ x'' = δ ∨ x'' = ε) (nxx' : x ≠ x') (nxx'' : x ≠ x'') (nx'x'' : x' ≠ x'')
    (b1 : ∃ T' ∈ P, c ∈ T' ∧ x ∈ T') (b2 : ∃ T' ∈ P, c ∈ T' ∧ x' ∈ T')
    (b3 : (∃ T' ∈ P, d ∈ T' ∧ x'' ∈ T') ∨ (∃ T' ∈ P, c ∈ T' ∧ x'' ∈ T')) :
    ∃ w w' u : V, w ∉ B ∧ w' ∉ B ∧ u ∉ B ∧ w ≠ w' ∧ G.Adj w c ∧ G.Adj w x ∧ G.Adj w' c ∧
      G.Adj w' x' ∧ ((G.Adj u d ∧ G.Adj u x'') ∨ (G.Adj u c ∧ G.Adj u x'' ∧ u ≠ w ∧ u ≠ w')) := by
  have hc : c = α ∨ c = β := by
    rcases hcd with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have hd : d = α ∨ d = β := by
    rcases hcd with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inr h
    · exact Or.inl h
  have hcB : c ∈ B := by
    rcases hc with h | h <;> rw [h] <;> assumption
  obtain ⟨T1, hT1, hc1, hx1⟩ := b1
  obtain ⟨T2, hT2, hc2, hx2⟩ := b2
  obtain ⟨w, hw, hwB, hwc, hwx⟩ := out T1 hT1 c x hc hx hc1 hx1
  obtain ⟨w', hw', hw'B, hw'c, hw'x⟩ := out T2 hT2 c x' hc hx' hc2 hx2
  have n12 : T1 ≠ T2 := by
    intro h
    exact nopair T1 hT1 x x' hx hx' nxx' ⟨hx1, h ▸ hx2⟩
  -- two triangles of the packing through `c` have different outside vertices
  have sep : ∀ T T' : Finset V, T ∈ P → T' ∈ P → T ≠ T' → ∀ v : V, v ∉ B → v ∈ T → v ∈ T' →
      c ∈ T → c ∈ T' → False := by
    intro T T' hT hT' hne v hvB hvT hvT' hcT hcT'
    have h := hP.2 T hT T' hT' hne
    rw [← Finset.coe_inter, Set.ncard_coe_finset] at h
    have h2 := two_common hcT hvT hcT' hvT' (fun hcv => hvB (hcv ▸ hcB))
    omega
  have nww' : w ≠ w' := by
    intro h
    exact sep T1 T2 hT1 hT2 n12 w hwB hw (h ▸ hw') hc1 hc2
  rcases b3 with ⟨T3, hT3, hd3, hx3⟩ | ⟨T3, hT3, hc3, hx3⟩
  · obtain ⟨u, -, huB, hud, hux⟩ := out T3 hT3 d x'' hd hx'' hd3 hx3
    exact ⟨w, w', u, hwB, hw'B, huB, nww', hwc, hwx, hw'c, hw'x, Or.inl ⟨hud, hux⟩⟩
  · obtain ⟨u, hu, huB, huc, hux⟩ := out T3 hT3 c x'' hc hx'' hc3 hx3
    have n13 : T1 ≠ T3 := by
      intro h
      exact nopair T1 hT1 x x'' hx hx'' nxx'' ⟨hx1, h ▸ hx3⟩
    have n23 : T2 ≠ T3 := by
      intro h
      exact nopair T2 hT2 x' x'' hx' hx'' nx'x'' ⟨hx2, h ▸ hx3⟩
    have nuw : u ≠ w := by
      intro h
      exact sep T1 T3 hT1 hT3 n13 w hwB hw (h ▸ hu) hc1 hc3
    have nuw' : u ≠ w' := by
      intro h
      exact sep T2 T3 hT2 hT3 n23 w' hw'B hw' (h ▸ hu) hc2 hc3
    exact ⟨w, w', u, hwB, hw'B, huB, nww', hwc, hwx, hw'c, hw'x, Or.inr ⟨huc, hux, nuw, nuw'⟩⟩

/-- In a graph with `ν = 4` and no drop, for two vertices `α`, `β` of a `K5` with other vertices
`γ`, `δ`, `ε`: one of `α`, `β`, call it `c`, has outside common neighbours `w ≠ w'` with two of the
other three, `x` and `x'`; and the third one `x''` has an outside common neighbour with the other of
`α`, `β`, or a further one with `c`. -/
lemma strong_cherry (G : SimpleGraph V) (hν : trianglePackingNumber G = 4)
    (hrob : ∀ (k : ℕ) (F : Finset (Sym2 V)), 1 ≤ k → k < trianglePackingNumber G →
      F.card ≤ 2 * k →
      trianglePackingNumber G < trianglePackingNumber (G.deleteEdges (F : Set (Sym2 V))) + k)
    {B : Finset V} (hB : G.IsNClique 5 B) {α β γ δ ε : V}
    (hα : α ∈ B) (hβ : β ∈ B) (hγ : γ ∈ B) (hδ : δ ∈ B) (hε : ε ∈ B)
    (nαβ : α ≠ β) (nαγ : α ≠ γ) (nαδ : α ≠ δ) (nαε : α ≠ ε) (nβγ : β ≠ γ) (nβδ : β ≠ δ)
    (nβε : β ≠ ε) (nγδ : γ ≠ δ) (nγε : γ ≠ ε) (nδε : δ ≠ ε)
    (hall : ∀ v ∈ B, v = α ∨ v = β ∨ v = γ ∨ v = δ ∨ v = ε) :
    ∃ c d x x' x'' w w' u : V, ((c = α ∧ d = β) ∨ (c = β ∧ d = α)) ∧
      (x = γ ∨ x = δ ∨ x = ε) ∧ (x' = γ ∨ x' = δ ∨ x' = ε) ∧ (x'' = γ ∨ x'' = δ ∨ x'' = ε) ∧
      x ≠ x' ∧ x ≠ x'' ∧ x' ≠ x'' ∧ w ∉ B ∧ w' ∉ B ∧ u ∉ B ∧ w ≠ w' ∧
      G.Adj w c ∧ G.Adj w x ∧ G.Adj w' c ∧ G.Adj w' x' ∧
      ((G.Adj u d ∧ G.Adj u x'') ∨ (G.Adj u c ∧ G.Adj u x'' ∧ u ≠ w ∧ u ≠ w')) := by
  obtain ⟨F, hF4, hFmem⟩ : ∃ F : Finset (Sym2 V), F.card ≤ 4 ∧ ∀ u v : V, s(u, v) ∈ F ↔
      ((u = α ∧ v = β ∨ u = β ∧ v = α) ∨ (u = γ ∧ v = δ ∨ u = δ ∧ v = γ) ∨
        (u = γ ∧ v = ε ∨ u = ε ∧ v = γ) ∨ (u = δ ∧ v = ε ∨ u = ε ∧ v = δ)) := by
    refine ⟨{s(α, β), s(γ, δ), s(γ, ε), s(δ, ε)}, Finset.card_le_four, fun u v => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
  have hle : G.deleteEdges (F : Set (Sym2 V)) ≤ G := SimpleGraph.deleteEdges_le _
  obtain ⟨P, hP, hPc⟩ := exists_packing (G.deleteEdges (F : Set (Sym2 V)))
  have hP3 : 3 ≤ P.ncard := by
    have h := hrob 2 F (by omega) (by omega) (by omega)
    omega
  -- two vertices of a triangle of `P` are adjacent in `G` and not joined by an edge of `F`
  have nadj : ∀ T' ∈ P, ∀ u ∈ T', ∀ v ∈ T', u ≠ v → G.Adj u v ∧ s(u, v) ∉ F := by
    intro T' hT' u hu v hv huv
    have h := (hP.1 T' hT').1 (Finset.mem_coe.2 hu) (Finset.mem_coe.2 hv) huv
    rw [SimpleGraph.deleteEdges_adj] at h
    exact ⟨h.1, fun hm => h.2 (Finset.mem_coe.2 hm)⟩
  have f0 : ∀ T' ∈ P, ¬ (α ∈ T' ∧ β ∈ T') := by
    rintro T' hT' ⟨h1, h2⟩
    have h := (nadj T' hT' α h1 β h2 nαβ).2
    rw [hFmem] at h
    grind
  have f1 : ∀ T' ∈ P, ¬ (γ ∈ T' ∧ δ ∈ T') := by
    rintro T' hT' ⟨h1, h2⟩
    have h := (nadj T' hT' γ h1 δ h2 nγδ).2
    rw [hFmem] at h
    grind
  have f2 : ∀ T' ∈ P, ¬ (γ ∈ T' ∧ ε ∈ T') := by
    rintro T' hT' ⟨h1, h2⟩
    have h := (nadj T' hT' γ h1 ε h2 nγε).2
    rw [hFmem] at h
    grind
  have f3 : ∀ T' ∈ P, ¬ (δ ∈ T' ∧ ε ∈ T') := by
    rintro T' hT' ⟨h1, h2⟩
    have h := (nadj T' hT' δ h1 ε h2 nδε).2
    rw [hFmem] at h
    grind
  have nopair : ∀ T' ∈ P, ∀ x x' : V, (x = γ ∨ x = δ ∨ x = ε) → (x' = γ ∨ x' = δ ∨ x' = ε) →
      x ≠ x' → ¬ (x ∈ T' ∧ x' ∈ T') := by
    intro T' hT' x x' hx hx' hne hmem
    have h1 := f1 T' hT'
    have h2 := f2 T' hT'
    have h3 := f3 T' hT'
    grind
  -- a triangle of `P` through one of `α`, `β` and one of `γ`, `δ`, `ε` has its third vertex outside
  have out : ∀ T' ∈ P, ∀ c x : V, (c = α ∨ c = β) → (x = γ ∨ x = δ ∨ x = ε) → c ∈ T' → x ∈ T' →
      ∃ w ∈ T', w ∉ B ∧ G.Adj w c ∧ G.Adj w x := by
    intro T' hT' c x hc hx hcT hxT
    have ncx : c ≠ x := by grind
    obtain ⟨w, hw, hwc, hwx⟩ := third (hP.1 T' hT').card_eq ncx
    have h1 := nadj T' hT' w hw c hcT hwc
    have h2 := nadj T' hT' w hw x hxT hwx
    refine ⟨w, hw, fun hwB => ?_, h1.1, h2.1⟩
    have hw5 := hall w hwB
    have h1' := h1.2
    have h2' := h2.2
    rw [hFmem] at h1' h2'
    grind
  -- each of `γ`, `δ`, `ε` lies with `α` or with `β` in a triangle of `P`
  have gγ : (∃ T' ∈ P, α ∈ T' ∧ γ ∈ T') ∨ (∃ T' ∈ P, β ∈ T' ∧ γ ∈ T') := by
    by_contra hcon
    have h := k5_extend hle hB hα hβ hγ hδ hε nαβ nαγ nβγ nγδ nγε nδε nαδ nαε nβδ nβε hP f0 f1 f2
      f3 (fun T' hT' h => hcon (Or.inl ⟨T', hT', h⟩)) (fun T' hT' h => hcon (Or.inr ⟨T', hT', h⟩))
    omega
  have gδ : (∃ T' ∈ P, α ∈ T' ∧ δ ∈ T') ∨ (∃ T' ∈ P, β ∈ T' ∧ δ ∈ T') := by
    by_contra hcon
    have h := k5_extend hle hB hα hβ hδ hγ hε nαβ nαδ nβδ nγδ.symm nδε nγε nαγ nαε nβγ nβε hP f0
      (fun T' hT' h => f1 T' hT' ⟨h.2, h.1⟩) f3 f2
      (fun T' hT' h => hcon (Or.inl ⟨T', hT', h⟩)) (fun T' hT' h => hcon (Or.inr ⟨T', hT', h⟩))
    omega
  have gε : (∃ T' ∈ P, α ∈ T' ∧ ε ∈ T') ∨ (∃ T' ∈ P, β ∈ T' ∧ ε ∈ T') := by
    by_contra hcon
    have h := k5_extend hle hB hα hβ hε hγ hδ nαβ nαε nβε nγε.symm nδε.symm nγδ nαγ nαδ nβγ nβδ hP
      f0 (fun T' hT' h => f2 T' hT' ⟨h.2, h.1⟩) (fun T' hT' h => f3 T' hT' ⟨h.2, h.1⟩) f1
      (fun T' hT' h => hcon (Or.inl ⟨T', hT', h⟩)) (fun T' hT' h => hcon (Or.inr ⟨T', hT', h⟩))
    omega
  -- two of the three lie with the same one of `α`, `β`
  have mk : ∀ c d x x' x'' : V, ((c = α ∧ d = β) ∨ (c = β ∧ d = α)) → (x = γ ∨ x = δ ∨ x = ε) →
      (x' = γ ∨ x' = δ ∨ x' = ε) → (x'' = γ ∨ x'' = δ ∨ x'' = ε) → x ≠ x' → x ≠ x'' → x' ≠ x'' →
      (∃ T' ∈ P, c ∈ T' ∧ x ∈ T') → (∃ T' ∈ P, c ∈ T' ∧ x' ∈ T') →
      ((∃ T' ∈ P, d ∈ T' ∧ x'' ∈ T') ∨ (∃ T' ∈ P, c ∈ T' ∧ x'' ∈ T')) →
      ∃ c d x x' x'' w w' u : V, ((c = α ∧ d = β) ∨ (c = β ∧ d = α)) ∧
        (x = γ ∨ x = δ ∨ x = ε) ∧ (x' = γ ∨ x' = δ ∨ x' = ε) ∧ (x'' = γ ∨ x'' = δ ∨ x'' = ε) ∧
        x ≠ x' ∧ x ≠ x'' ∧ x' ≠ x'' ∧ w ∉ B ∧ w' ∉ B ∧ u ∉ B ∧ w ≠ w' ∧
        G.Adj w c ∧ G.Adj w x ∧ G.Adj w' c ∧ G.Adj w' x' ∧
        ((G.Adj u d ∧ G.Adj u x'') ∨ (G.Adj u c ∧ G.Adj u x'' ∧ u ≠ w ∧ u ≠ w')) := by
    intro c d x x' x'' hcd hx hx' hx'' n1 n2 n3 b1 b2 b3
    obtain ⟨w, w', u, h⟩ := cherry_of_bad hP hα hβ out nopair hcd hx hx' hx'' n1 n2 n3 b1 b2 b3
    exact ⟨c, d, x, x', x'', w, w', u, hcd, hx, hx', hx'', n1, n2, n3, h⟩
  have iγ : γ = γ ∨ γ = δ ∨ γ = ε := Or.inl rfl
  have iδ : δ = γ ∨ δ = δ ∨ δ = ε := Or.inr (Or.inl rfl)
  have iε : ε = γ ∨ ε = δ ∨ ε = ε := Or.inr (Or.inr rfl)
  have cα : (α = α ∧ β = β) ∨ (α = β ∧ β = α) := Or.inl ⟨rfl, rfl⟩
  have cβ : (β = α ∧ α = β) ∨ (β = β ∧ α = α) := Or.inr ⟨rfl, rfl⟩
  rcases gγ with aγ | bγ <;> rcases gδ with aδ | bδ <;> rcases gε with aε | bε
  · exact mk α β γ δ ε cα iγ iδ iε nγδ nγε nδε aγ aδ (Or.inr aε)
  · exact mk α β γ δ ε cα iγ iδ iε nγδ nγε nδε aγ aδ (Or.inl bε)
  · exact mk α β γ ε δ cα iγ iε iδ nγε nγδ nδε.symm aγ aε (Or.inl bδ)
  · exact mk β α δ ε γ cβ iδ iε iγ nδε nγδ.symm nγε.symm bδ bε (Or.inl aγ)
  · exact mk α β δ ε γ cα iδ iε iγ nδε nγδ.symm nγε.symm aδ aε (Or.inl bγ)
  · exact mk β α γ ε δ cβ iγ iε iδ nγε nγδ nδε.symm bγ bε (Or.inl aδ)
  · exact mk β α γ δ ε cβ iγ iδ iε nγδ nγε nδε bγ bδ (Or.inl aε)
  · exact mk β α γ δ ε cβ iγ iδ iε nγδ nγε nδε bγ bδ (Or.inr bε)

/-- Second stage when the cherry of the pair `g`, `g'` sits at `g` and one of its leaves is `α`. -/
lemma stage2x (G : SimpleGraph V) (hν : trianglePackingNumber G = 4) {B : Finset V}
    (hB : G.IsNClique 5 B) {α g g' β ε x' x'' wg wg' r r' u : V}
    (hα : α ∈ B) (hg : g ∈ B) (hg' : g' ∈ B) (hβ : β ∈ B) (hε : ε ∈ B)
    (nαg : α ≠ g) (nαg' : α ≠ g') (ngg' : g ≠ g') (nβα : β ≠ α) (nβg : β ≠ g)
    (nβg' : β ≠ g') (nεα : ε ≠ α) (nεg : ε ≠ g) (nεg' : ε ≠ g')
    (hx' : x' = β ∨ x' = ε) (hx'' : x'' = β ∨ x'' = ε) (nx : x' ≠ x'')
    (hwg : wg ∉ B) (hwg' : wg' ∉ B) (nw : wg ≠ wg')
    (awg : G.Adj wg g) (aw'α : G.Adj wg' α) (aw'g' : G.Adj wg' g')
    (cl : ∀ x0 w : V, (x0 = β ∨ x0 = ε) → w ∉ B → G.Adj w g → G.Adj w x0 → w = wg)
    (cl' : ∀ x0 w : V, (x0 = β ∨ x0 = ε) → w ∉ B → G.Adj w g' → G.Adj w x0 → w = wg')
    (hr : r ∉ B) (hr' : r' ∉ B) (hu : u ∉ B) (nrr' : r ≠ r')
    (arg : G.Adj r g) (arα : G.Adj r α) (ar'g : G.Adj r' g) (ar'x' : G.Adj r' x')
    (third : (G.Adj u g' ∧ G.Adj u x'') ∨ (G.Adj u g ∧ G.Adj u x'' ∧ u ≠ r ∧ u ≠ r')) :
    False := by
  have e1 : r' = wg := cl x' r' hx' hr' ar'g ar'x'
  have awx' : G.Adj wg x' := e1 ▸ ar'x'
  have nwr : wg ≠ r := fun h => nrr' (h ▸ e1).symm
  have hx'B : x' ∈ B := by
    rcases hx' with h | h <;> rw [h] <;> assumption
  have hx''B : x'' ∈ B := by
    rcases hx'' with h | h <;> rw [h] <;> assumption
  have e2 : r = wg' := by
    by_contra hne
    exact path_false G hν hB (p1 := x') (p2 := g) (p3 := α) (p4 := g') (p5 := x'') hx'B hg hα hg'
      hx''B (by grind) (by grind) (by grind) nx (Ne.symm nαg) ngg' (by grind) nαg' (by grind)
      (by grind) hwg hr hwg' nwr hne awx' awg arg arα aw'α aw'g'
  have aw'g : G.Adj wg' g := e2 ▸ arg
  rcases third with ⟨aug', aux''⟩ | ⟨aug, aux'', -, nur'⟩
  · have e3 : u = wg' := cl' x'' u hx'' hu aug' aux''
    have aw'x'' : G.Adj wg' x'' := e3 ▸ aux''
    exact nw (cl x'' wg' hx'' hwg' aw'g aw'x'').symm
  · have e3 : u = wg := cl x'' u hx'' hu aug aux''
    exact nur' (e3.trans e1.symm)

/-- Second stage: a cherry at `α` with leaves `g`, `g'`, a single outside common neighbour for each
of `gβ`, `gε`, `g'β`, `g'ε`, and the triangles given by `strong_cherry` at `g` cannot coexist. -/
lemma stage2 (G : SimpleGraph V) (hν : trianglePackingNumber G = 4) {B : Finset V}
    (hB : G.IsNClique 5 B) {α g g' β ε x x' x'' wg wg' r r' u : V}
    (hα : α ∈ B) (hg : g ∈ B) (hg' : g' ∈ B) (hβ : β ∈ B) (hε : ε ∈ B)
    (nαg : α ≠ g) (nαg' : α ≠ g') (ngg' : g ≠ g') (nβα : β ≠ α) (nβg : β ≠ g)
    (nβg' : β ≠ g') (nεα : ε ≠ α) (nεg : ε ≠ g) (nεg' : ε ≠ g')
    (hx : x = α ∨ x = β ∨ x = ε) (hx' : x' = α ∨ x' = β ∨ x' = ε)
    (hx'' : x'' = α ∨ x'' = β ∨ x'' = ε) (nxx' : x ≠ x') (nxx'' : x ≠ x'') (nx'x'' : x' ≠ x'')
    (hwg : wg ∉ B) (hwg' : wg' ∉ B) (nw : wg ≠ wg')
    (awg : G.Adj wg g) (aw'α : G.Adj wg' α) (aw'g' : G.Adj wg' g')
    (cl : ∀ x0 w : V, (x0 = β ∨ x0 = ε) → w ∉ B → G.Adj w g → G.Adj w x0 → w = wg)
    (cl' : ∀ x0 w : V, (x0 = β ∨ x0 = ε) → w ∉ B → G.Adj w g' → G.Adj w x0 → w = wg')
    (hr : r ∉ B) (hr' : r' ∉ B) (hu : u ∉ B) (nrr' : r ≠ r')
    (arg : G.Adj r g) (arx : G.Adj r x) (ar'g : G.Adj r' g) (ar'x' : G.Adj r' x')
    (third : (G.Adj u g' ∧ G.Adj u x'') ∨ (G.Adj u g ∧ G.Adj u x'' ∧ u ≠ r ∧ u ≠ r')) :
    False := by
  rcases hx with hxα | hxβε
  · -- the leaf of `r` is `α`
    have hx'2 : x' = β ∨ x' = ε := by
      rcases hx' with h | h | h
      · exact absurd (hxα.trans h.symm) nxx'
      · exact Or.inl h
      · exact Or.inr h
    have hx''2 : x'' = β ∨ x'' = ε := by
      rcases hx'' with h | h | h
      · exact absurd (hxα.trans h.symm) nxx''
      · exact Or.inl h
      · exact Or.inr h
    exact stage2x G hν hB hα hg hg' hβ hε nαg nαg' ngg' nβα nβg nβg' nεα nεg nεg' hx'2 hx''2
      nx'x'' hwg hwg' nw awg aw'α aw'g' cl cl' hr hr' hu nrr' arg (hxα ▸ arx) ar'g ar'x' third
  · rcases hx' with hx'α | hx'βε
    · -- the leaf of `r'` is `α`: the same with `r` and `r'` exchanged
      have hx''2 : x'' = β ∨ x'' = ε := by
        rcases hx'' with h | h | h
        · exact absurd (hx'α.trans h.symm) nx'x''
        · exact Or.inl h
        · exact Or.inr h
      exact stage2x G hν hB hα hg hg' hβ hε nαg nαg' ngg' nβα nβg nβg' nεα nεg nεg' hxβε hx''2
        nxx'' hwg hwg' nw awg aw'α aw'g' cl cl' hr' hr hu nrr'.symm ar'g (hx'α ▸ ar'x') arg arx
        (third.imp id fun h => ⟨h.1, h.2.1, h.2.2.2, h.2.2.1⟩)
    · -- both leaves among `β`, `ε`: both outside vertices equal `wg`
      exact nrr' ((cl x r hxβε hr arg arx).trans (cl x' r' hx'βε hr' ar'g ar'x').symm)

/-- A `K5` of a graph with `ν = 4` and no drop has no cherry: no vertex `α` with outside common
neighbours `w1 ≠ w2` towards two other vertices `γ`, `δ`. -/
lemma cherry_false (G : SimpleGraph V) (hν : trianglePackingNumber G = 4)
    (hrob : ∀ (k : ℕ) (F : Finset (Sym2 V)), 1 ≤ k → k < trianglePackingNumber G →
      F.card ≤ 2 * k →
      trianglePackingNumber G < trianglePackingNumber (G.deleteEdges (F : Set (Sym2 V))) + k)
    {B : Finset V} (hB : G.IsNClique 5 B) {α γ δ w1 w2 : V}
    (hα : α ∈ B) (hγ : γ ∈ B) (hδ : δ ∈ B) (nαγ : α ≠ γ) (nαδ : α ≠ δ) (nγδ : γ ≠ δ)
    (h1 : w1 ∉ B) (h2 : w2 ∉ B) (n12 : w1 ≠ w2)
    (a1α : G.Adj w1 α) (a1γ : G.Adj w1 γ) (a2α : G.Adj w2 α) (a2δ : G.Adj w2 δ) : False := by
  obtain ⟨β, ε, hβ, hε, nβε, nβα, nβγ, nβδ, nεα, nεγ, nεδ, hall⟩ :=
    rest_two hB.card_eq hα hγ hδ nαγ nαδ nγδ
  -- outside common neighbours of `γ` with `β` or `ε` equal `w1`; of `δ`, `w2`
  have clγ : ∀ x0 w : V, (x0 = β ∨ x0 = ε) → w ∉ B → G.Adj w γ → G.Adj w x0 → w = w1 := by
    intro x0 w hx0 hw awγ awx0
    by_contra hne
    rcases hx0 with h | h
    · rw [h] at awx0
      exact path_false G hν hB (p1 := δ) (p2 := α) (p3 := γ) (p4 := β) (p5 := ε) hδ hα hγ hβ hε
        nαδ.symm nγδ.symm nβδ.symm nεδ.symm nαγ nβα.symm nεα.symm nβγ.symm nεγ.symm nβε
        h2 h1 hw n12.symm (fun h' => hne h'.symm) a2δ a2α a1α a1γ awγ awx0
    · rw [h] at awx0
      exact path_false G hν hB (p1 := δ) (p2 := α) (p3 := γ) (p4 := ε) (p5 := β) hδ hα hγ hε hβ
        nαδ.symm nγδ.symm nεδ.symm nβδ.symm nαγ nεα.symm nβα.symm nεγ.symm nβγ.symm nβε.symm
        h2 h1 hw n12.symm (fun h' => hne h'.symm) a2δ a2α a1α a1γ awγ awx0
  have clδ : ∀ x0 w : V, (x0 = β ∨ x0 = ε) → w ∉ B → G.Adj w δ → G.Adj w x0 → w = w2 := by
    intro x0 w hx0 hw awδ awx0
    by_contra hne
    rcases hx0 with h | h
    · rw [h] at awx0
      exact path_false G hν hB (p1 := γ) (p2 := α) (p3 := δ) (p4 := β) (p5 := ε) hγ hα hδ hβ hε
        nαγ.symm nγδ nβγ.symm nεγ.symm nαδ nβα.symm nεα.symm nβδ.symm nεδ.symm nβε
        h1 h2 hw n12 (fun h' => hne h'.symm) a1γ a1α a2α a2δ awδ awx0
    · rw [h] at awx0
      exact path_false G hν hB (p1 := γ) (p2 := α) (p3 := δ) (p4 := ε) (p5 := β) hγ hα hδ hε hβ
        nαγ.symm nγδ nεγ.symm nβγ.symm nαδ nεα.symm nβα.symm nεδ.symm nβδ.symm nβε.symm
        h1 h2 hw n12 (fun h' => hne h'.symm) a1γ a1α a2α a2δ awδ awx0
  have hall' : ∀ v ∈ B, v = γ ∨ v = δ ∨ v = α ∨ v = β ∨ v = ε := by
    intro v hv
    rcases hall v hv with h | h | h | h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  obtain ⟨c, d, x, x', x'', r, r', u, hcd, hx, hx', hx'', nxx', nxx'', nx'x'', hr, hr', hu, nrr',
    arc, arx, ar'c, ar'x', third⟩ :=
    strong_cherry G hν hrob hB hγ hδ hα hβ hε nγδ nαγ.symm nβγ.symm nεγ.symm nαδ.symm nβδ.symm
      nεδ.symm nβα.symm nεα.symm nβε hall'
  rcases hcd with ⟨hc, hd⟩ | ⟨hc, hd⟩
  · rw [hc] at arc ar'c third
    rw [hd] at third
    exact stage2 G hν hB hα hγ hδ hβ hε nαγ nαδ nγδ nβα nβγ nβδ nεα nεγ nεδ hx hx' hx'' nxx' nxx''
      nx'x'' h1 h2 n12 a1γ a2α a2δ clγ clδ hr hr' hu nrr' arc arx ar'c ar'x' third
  · rw [hc] at arc ar'c third
    rw [hd] at third
    exact stage2 G hν hB hα hδ hγ hβ hε nαδ nαγ nγδ.symm nβα nβδ nβγ nεα nεδ nεγ hx hx' hx'' nxx'
      nxx'' nx'x'' h2 h1 n12.symm a2δ a1α a1γ clδ clγ hr hr' hu nrr' arc arx ar'c ar'x' third

/-- A graph with `ν = 4` and no drop contains no `K5`. -/
theorem no_K5 (G : SimpleGraph V) (hν : trianglePackingNumber G = 4)
    (hrob : ∀ (k : ℕ) (F : Finset (Sym2 V)), 1 ≤ k → k < trianglePackingNumber G →
      F.card ≤ 2 * k →
      trianglePackingNumber G < trianglePackingNumber (G.deleteEdges (F : Set (Sym2 V))) + k)
    {B : Finset V} (hB : G.IsNClique 5 B) : False := by
  obtain ⟨α, hα, β, hβ, nαβ⟩ := Finset.one_lt_card.mp (by rw [hB.card_eq]; norm_num)
  obtain ⟨γ, δ, ε, hγ, hδ, hε, nγδ, nγε, nδε, nγα, nγβ, nδα, nδβ, nεα, nεβ, hall⟩ :=
    rest_three hB.card_eq hα hβ nαβ
  obtain ⟨c, d, x, x', x'', w, w', u, hcd, hx, hx', -, nxx', -, -, hw, hw', -, nww', awc, awx,
    aw'c, aw'x', -⟩ :=
    strong_cherry G hν hrob hB hα hβ hγ hδ hε nαβ nγα.symm nδα.symm nεα.symm nγβ.symm nδβ.symm
      nεβ.symm nγδ nγε nδε hall
  have hcB : c ∈ B := by
    rcases hcd with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
  have hxB : x ∈ B := by
    rcases hx with h | h | h <;> rw [h] <;> assumption
  have hx'B : x' ∈ B := by
    rcases hx' with h | h | h <;> rw [h] <;> assumption
  have ncx : c ≠ x := by grind
  have ncx' : c ≠ x' := by grind
  exact cherry_false G hν hrob hB hcB hxB hx'B ncx ncx' nxx' hw hw' nww' awc awx aw'c aw'x'

end block

/-- The two hypotheses give the bound once an outer edge `ax` has a common neighbour `w` of its
ends outside the six vertices: `w` is adjacent to `b` or it is not. -/
lemma split (h1 : H1) (h2 : H2) {V : Type} [Fintype V] (G : SimpleGraph V)
    (hν : trianglePackingNumber G = 4)
    (hrob : ∀ (k : ℕ) (F : Finset (Sym2 V)), 1 ≤ k → k < trianglePackingNumber G →
      F.card ≤ 2 * k →
      trianglePackingNumber G < trianglePackingNumber (G.deleteEdges (F : Set (Sym2 V))) + k)
    (hK5 : ∀ B : Finset V, ¬ G.IsNClique 5 B) {a b c x y z w : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) (hax : G.Adj a x) (hbx : G.Adj b x)
    (hay : G.Adj a y) (hcy : G.Adj c y) (hbz : G.Adj b z) (hcz : G.Adj c z)
    (n1 : x ≠ c) (n2 : y ≠ b) (n3 : z ≠ a) (n4 : x ≠ y) (n5 : x ≠ z) (n6 : y ≠ z)
    (wb : w ≠ b) (wc : w ≠ c) (wy : w ≠ y) (wz : w ≠ z) (hwa : G.Adj w a) (hwx : G.Adj w x) :
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G := by
  by_cases hwb : G.Adj w b
  · exact h1 V G hν hrob hK5 ⟨a, b, c, x, y, z, w, hab, hac, hbc, hax, hbx, hay, hcy, hbz, hcz,
      n1, n2, n3, n4, n5, n6, wb, wc, wy, wz, hwa, hwx, hwb⟩
  · exact h2 V G hν hrob hK5 ⟨a, b, c, x, y, z, w, hab, hac, hbc, hax, hbx, hay, hcy, hbz, hcz,
      n1, n2, n3, n4, n5, n6, wb, wc, wy, wz, hwa, hwx, hwb⟩

lemma iff_of_not_iff {A B C : Prop} (h1 : ¬ (A ↔ B)) (h2 : ¬ (C ↔ A)) : (C ↔ B) := by
  tauto

section sides

variable {V : Type} [DecidableEq V]

/-- Two distinct vertices of `U` on the same side of `P` form one of the pairs inside `P` or inside
the rest of `U`. -/
lemma same_side {U P : Finset V} {u v : V} (hu : u ∈ U) (hv : v ∈ U) (huv : u ≠ v)
    (hiff : u ∈ P ↔ v ∈ P) :
    s(u, v) ∈ P.offDiag.image Sym2.mk.uncurry ∪ (U \ P).offDiag.image Sym2.mk.uncurry := by
  by_cases hup : u ∈ P
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨(u, v), Finset.mem_offDiag.mpr ⟨hup, hiff.mp hup, huv⟩, rfl⟩)
  · have hvp : v ∉ P := fun h => hup (hiff.mpr h)
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(u, v), Finset.mem_offDiag.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hu, hup⟩, Finset.mem_sdiff.mpr ⟨hv, hvp⟩, huv⟩, rfl⟩)

/-- With `P` a triple inside a set `U` of at most six vertices there are at most six such pairs. -/
lemma side_card {U P : Finset V} (hPU : P ⊆ U) (hP3 : P.card = 3) (hU6 : U.card ≤ 6) :
    (P.offDiag.image Sym2.mk.uncurry ∪ (U \ P).offDiag.image Sym2.mk.uncurry).card ≤ 6 := by
  have h0 := Finset.card_sdiff_add_card_eq_card hPU
  have h1 := Finset.card_union_le (P.offDiag.image Sym2.mk.uncurry)
    ((U \ P).offDiag.image Sym2.mk.uncurry)
  rw [Sym2.card_image_offDiag, Sym2.card_image_offDiag, hP3] at h1
  have h2 : (U \ P).card.choose 2 ≤ Nat.choose 3 2 := Nat.choose_le_choose 2 (by omega)
  have h3 : Nat.choose 3 2 = 3 := by decide
  omega

/-- Let `E` be a set of pairs of `U` such that no pair of `E` with one end in `P` and the other
outside `P` has a common neighbour of its ends outside `U`. Then a triangle through a pair of `E`
contains two vertices of `U` on the same side of `P`. -/
lemma cross_step (G : SimpleGraph V) {U P : Finset V} {E : Finset (Sym2 V)}
    (hno : ¬ ∃ u v w : V, u ∈ P ∧ v ∉ P ∧ s(u, v) ∈ E ∧ w ∉ U ∧ G.Adj w u ∧ G.Adj w v)
    {t : Finset V} (ht : G.IsNClique 3 t) {p q : V} (hpU : p ∈ U) (hqU : q ∈ U) (hpq : p ≠ q)
    (hpet : s(p, q) ∈ E) (hp : p ∈ t) (hq : q ∈ t) :
    ∃ u ∈ t, ∃ v ∈ t, u ≠ v ∧
      s(u, v) ∈ P.offDiag.image Sym2.mk.uncurry ∪ (U \ P).offDiag.image Sym2.mk.uncurry := by
  by_cases hiff : (p ∈ P ↔ q ∈ P)
  · exact ⟨p, hp, q, hq, hpq, same_side hpU hqU hpq hiff⟩
  · obtain ⟨r, hr, hrp, hrq⟩ := third ht.card_eq hpq
    have arp := ht.1 (Finset.mem_coe.2 hr) (Finset.mem_coe.2 hp) hrp
    have arq := ht.1 (Finset.mem_coe.2 hr) (Finset.mem_coe.2 hq) hrq
    have hrU : r ∈ U := by
      by_contra hrU
      by_cases hpP : p ∈ P
      · have hqP : q ∉ P := fun h => hiff ⟨fun _ => h, fun _ => hpP⟩
        exact hno ⟨p, q, r, hpP, hqP, hpet, hrU, arp, arq⟩
      · have hqP : q ∈ P := by
          by_contra hqP
          exact hiff ⟨fun h => absurd h hpP, fun h => absurd h hqP⟩
        have hpet' : s(q, p) ∈ E := by
          rw [show s(q, p) = s(p, q) from Sym2.eq_swap]
          exact hpet
        exact hno ⟨q, p, r, hqP, hpP, hpet', hrU, arq, arp⟩
    by_cases hrp' : (r ∈ P ↔ p ∈ P)
    · exact ⟨r, hr, p, hp, hrp, same_side hrU hpU hrp hrp'⟩
    · exact ⟨r, hr, q, hq, hrq, same_side hrU hqU hrq (iff_of_not_iff hiff hrp')⟩

/-- A petal edge with one end among `a b c` and the other outside is an outer edge. -/
lemma outer_cases {a b c x y z u v : V} (hu : u ∈ ({a, b, c} : Finset V))
    (hv : v ∉ ({a, b, c} : Finset V))
    (hpet : s(u, v) ∈ ({s(a, b), s(a, x), s(b, x), s(a, c), s(a, y), s(c, y), s(b, c), s(b, z),
        s(c, z)} : Finset (Sym2 V))) :
    (u = a ∧ v = x) ∨ (u = b ∧ v = x) ∨ (u = a ∧ v = y) ∨ (u = c ∧ v = y) ∨
      (u = b ∧ v = z) ∨ (u = c ∧ v = z) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu hv
  simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hpet
  grind

end sides

/-- In a graph with `ν = 4` and no drop, every split of the six vertices of the configuration into
a triple `P` and the other three is crossed by a petal edge whose ends have a common neighbour
outside the six vertices. Otherwise the pairs inside `P` and inside the other triple meet every
triangle sharing an edge with a petal, and with the three petals they are a drop with `k = 3`. -/
lemma crossing {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hν : trianglePackingNumber G = 4)
    (hrob : ∀ (k : ℕ) (F : Finset (Sym2 V)), 1 ≤ k → k < trianglePackingNumber G →
      F.card ≤ 2 * k →
      trianglePackingNumber G < trianglePackingNumber (G.deleteEdges (F : Set (Sym2 V))) + k)
    {a b c x y z : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) (hax : G.Adj a x) (hbx : G.Adj b x)
    (hay : G.Adj a y) (hcy : G.Adj c y) (hbz : G.Adj b z) (hcz : G.Adj c z)
    (n1 : x ≠ c) (n2 : y ≠ b) (n3 : z ≠ a) (n4 : x ≠ y) (n5 : x ≠ z) (n6 : y ≠ z)
    {P : Finset V} (hPU : P ⊆ {a, b, c, x, y, z}) (hP3 : P.card = 3) :
    ∃ u v w : V, u ∈ P ∧ v ∉ P ∧
      s(u, v) ∈ ({s(a, b), s(a, x), s(b, x), s(a, c), s(a, y), s(c, y), s(b, c), s(b, z),
        s(c, z)} : Finset (Sym2 V)) ∧
      w ∉ ({a, b, c, x, y, z} : Finset V) ∧ G.Adj w u ∧ G.Adj w v := by
  by_contra hno
  have hF6 := side_card hPU hP3 Finset.card_le_six
  have hcov : ∀ t : Finset V, G.IsNClique 3 t →
      ∀ T ∈ ({{a, b, x}, {a, c, y}, {b, c, z}} : Set (Finset V)),
      2 ≤ ((t : Set V) ∩ (T : Set V)).ncard → ∃ u ∈ t, ∃ v ∈ t, u ≠ v ∧
        s(u, v) ∈ P.offDiag.image Sym2.mk.uncurry ∪
          (({a, b, c, x, y, z} : Finset V) \ P).offDiag.image Sym2.mk.uncurry := by
    intro t ht T hT hsh
    rw [← Finset.coe_inter, Set.ncard_coe_finset] at hsh
    have hT' : T = {a, b, x} ∨ T = {a, c, y} ∨ T = {b, c, z} := by simpa using hT
    rcases hT' with rfl | rfl | rfl
    · rcases two_of hsh with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact cross_step G hno ht (by simp) (by simp) hab.ne (by simp) h1 h2
      · exact cross_step G hno ht (by simp) (by simp) hax.ne (by simp) h1 h2
      · exact cross_step G hno ht (by simp) (by simp) hbx.ne (by simp) h1 h2
    · rcases two_of hsh with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact cross_step G hno ht (by simp) (by simp) hac.ne (by simp) h1 h2
      · exact cross_step G hno ht (by simp) (by simp) hay.ne (by simp) h1 h2
      · exact cross_step G hno ht (by simp) (by simp) hcy.ne (by simp) h1 h2
    · rcases two_of hsh with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact cross_step G hno ht (by simp) (by simp) hbc.ne (by simp) h1 h2
      · exact cross_step G hno ht (by simp) (by simp) hbz.ne (by simp) h1 h2
      · exact cross_step G hno ht (by simp) (by simp) hcz.ne (by simp) h1 h2
  obtain ⟨hS, hS3⟩ := petals_packing G hab hac hbc hax hbx hay hcy hbz hcz n1 n2 n3 n4 n5 n6
  have hdrop := drop_of_cover G hS _ hcov
  have h3 := hrob 3 _ (by omega) (by omega) (le_trans hF6 (by norm_num))
  rw [hS3] at hdrop
  omega

theorem main : H1 → H2 → OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 V _ G hν hrob hforce
  classical
  obtain ⟨a, b, c, x, y, z, hab, hac, hbc, hax, hbx, hay, hcy, hbz, hcz, n1, n2, n3, n4, n5, n6⟩ :=
    hforce
  -- some outer edge has a common neighbour of its ends outside the six vertices
  have hsub : ({a, b, c} : Finset V) ⊆ {a, b, c, x, y, z} := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
    rcases hp with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  obtain ⟨u, v, w, hu, hv, hpet, hw, hwu, hwv⟩ :=
    crossing G hν hrob hab hac hbc hax hbx hay hcy hbz hcz n1 n2 n3 n4 n5 n6 hsub
      (Finset.card_eq_three.mpr ⟨a, b, c, hab.ne, hac.ne, hbc.ne, rfl⟩)
  have D := outer_cases hu hv hpet
  have hK5 : ∀ B : Finset V, ¬ G.IsNClique 5 B := fun B hB => no_K5 G hν hrob hB
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  obtain ⟨wa, wb, wc, wx, wy, wz⟩ := hw
  -- relabel so that the edge is `ax`
  rcases D with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact split h1 h2 G hν hrob hK5 hab hac hbc hax hbx hay hcy hbz hcz n1 n2 n3 n4 n5 n6
      wb wc wy wz hwu hwv
  · exact split h1 h2 G hν hrob hK5 hab.symm hbc hac hbx hax hbz hcz hay hcy n1 n3 n2 n5 n4 n6.symm
      wa wc wz wy hwu hwv
  · exact split h1 h2 G hν hrob hK5 hac hab hbc.symm hay hcy hax hbx hcz hbz n2 n1 n3 n4.symm n6 n5
      wc wb wx wz hwu hwv
  · exact split h1 h2 G hν hrob hK5 hac.symm hbc.symm hab hcy hay hcz hbz hax hbx n2 n3 n1 n6
      n4.symm n5.symm wa wb wz wx hwu hwv
  · exact split h1 h2 G hν hrob hK5 hbc hab.symm hac.symm hbz hcz hbx hax hcy hay n3 n1 n2 n5.symm
      n6.symm n4 wc wa wx wy hwu hwv
  · exact split h1 h2 G hν hrob hK5 hbc.symm hac.symm hab.symm hcz hbz hcy hay hbx hax n3 n2 n1
      n6.symm n5.symm n4.symm wb wa wy wx hwu hwv

end OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1
