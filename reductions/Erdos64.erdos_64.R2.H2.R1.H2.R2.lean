import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1
import Mathlib

/-!
# Cubic neighborhoods and triangles in the Erdős–Gyárfás conjecture

Apply the closure-growth assumption to disjoint parts of the cubic induced graph.
Each part needs all but at most two neighbors of an external vertex. A vertex
of degree four can serve two disjoint parts, and a higher-degree vertex only
one. The codegree bound also forces a cubic vertex at distance two from every
vertex. A cubic triangle must extend along cubic edges to five distinct cubic
vertices. If all triangles are mixed, exactly one vertex in each has higher
degree, and different triangles have disjoint cubic pairs.
-/

namespace OMA.R_Erdos64_erdos_64_R2_H2_R1_H2_R2

open Finset SimpleGraph

/-- The branch with a cubic triangle and two additional connected cubic vertices. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    9 ≤ n →
    3 ≤ G.minDegree →
    2 * n < 3 * (univ.filter (fun x => G.degree x = 3)).card →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
    (∀ a b, G.Adj a b → G.degree a = 3 → G.degree b = 3 →
      (∀ z, G.Adj a z → z ≠ b → G.degree z ≠ 3) →
      (∀ z, G.Adj b z → z ≠ a → G.degree z ≠ 3) →
      ∃ v, G.degree v = 4 ∧ G.Adj v a ∧ G.Adj v b) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 8 ⊑ G →
    (∀ C : Finset (Fin n), C.Nonempty → (∃ x, x ∉ C) →
      (∀ ⦃a b⦄, a ∈ C → G.Adj a b → G.degree b = 3 → b ∈ C) →
      ∃ v ∉ C, 4 ≤ G.degree v ∧ G.degree v - 2 ≤ ((G.neighborFinset v) ∩ C).card) →
    (∀ (m : ℕ) [NeZero m], 3 ≤ m → ∀ e : Fin (2 * m) ↪ Fin n,
      (∀ i, G.Adj (e i) (e (i + 1))) →
      ¬ (∀ i : Fin m, G.Adj (e ⟨2 * i.val, by omega⟩)
        (e ⟨2 * (i + 1).val, by have := (i + 1).isLt; omega⟩))) →
    (∀ a, ∃ b z, G.Adj a b ∧ G.Adj b z ∧ z ≠ a ∧ ¬ G.Adj a z ∧ G.degree z = 3) →
    (∀ parts : Finset (Finset (Fin n)),
      (∀ C ∈ parts, ∀ D ∈ parts, C ≠ D → Disjoint C D) →
      (∀ C ∈ parts, C.Nonempty ∧ (∃ x, x ∉ C) ∧
        ∀ ⦃u w⦄, u ∈ C → G.Adj u w → G.degree w = 3 → w ∈ C) →
      parts.card ≤ 2 * (univ.filter (fun v => G.degree v = 4)).card +
        (univ.filter (fun v => 5 ≤ G.degree v)).card) →
    (∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
      G.degree a = 3 ∧ G.degree b = 3 ∧ G.degree c = 3 ∧
      ∃ x ∉ ({a, b, c} : Finset (Fin n)), G.degree x = 3 ∧
        (∃ u ∈ ({a, b, c} : Finset (Fin n)), G.Adj u x) ∧
        ∃ z ∉ insert x ({a, b, c} : Finset (Fin n)), G.degree z = 3 ∧
          ∃ w ∈ insert x ({a, b, c} : Finset (Fin n)), G.Adj w z) →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- The branch where each triangle has one high-degree vertex and its cubic pair is unique. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    9 ≤ n →
    3 ≤ G.minDegree →
    2 * n < 3 * (univ.filter (fun x => G.degree x = 3)).card →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
    (∀ a b, G.Adj a b → G.degree a = 3 → G.degree b = 3 →
      (∀ z, G.Adj a z → z ≠ b → G.degree z ≠ 3) →
      (∀ z, G.Adj b z → z ≠ a → G.degree z ≠ 3) →
      ∃ v, G.degree v = 4 ∧ G.Adj v a ∧ G.Adj v b) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 8 ⊑ G →
    (∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    (∀ C : Finset (Fin n), C.Nonempty → (∃ x, x ∉ C) →
      (∀ ⦃a b⦄, a ∈ C → G.Adj a b → G.degree b = 3 → b ∈ C) →
      ∃ v ∉ C, 4 ≤ G.degree v ∧ G.degree v - 2 ≤ ((G.neighborFinset v) ∩ C).card) →
    (∀ (m : ℕ) [NeZero m], 3 ≤ m → ∀ e : Fin (2 * m) ↪ Fin n,
      (∀ i, G.Adj (e i) (e (i + 1))) →
      ¬ (∀ i : Fin m, G.Adj (e ⟨2 * i.val, by omega⟩)
        (e ⟨2 * (i + 1).val, by have := (i + 1).isLt; omega⟩))) →
    (∀ a, ∃ b z, G.Adj a b ∧ G.Adj b z ∧ z ≠ a ∧ ¬ G.Adj a z ∧ G.degree z = 3) →
    (∀ parts : Finset (Finset (Fin n)),
      (∀ C ∈ parts, ∀ D ∈ parts, C ≠ D → Disjoint C D) →
      (∀ C ∈ parts, C.Nonempty ∧ (∃ x, x ∉ C) ∧
        ∀ ⦃u w⦄, u ∈ C → G.Adj u w → G.degree w = 3 → w ∈ C) →
      parts.card ≤ 2 * (univ.filter (fun v => G.degree v = 4)).card +
        (univ.filter (fun v => 5 ≤ G.degree v)).card) →
    (∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a →
      4 ≤ G.degree a ∨ 4 ≤ G.degree b ∨ 4 ≤ G.degree c) →
    (∀ a x y u w, G.degree a = 3 → G.Adj a x → G.Adj a y → G.Adj x y →
      G.Adj a u → G.Adj a w → G.Adj u w → ({x, y} : Finset (Fin n)) = {u, w}) →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

section Counting

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Each witnessed disjoint part uses at least d-2 distinct neighbors. -/
theorem neighbor_budget (v : V) (parts : Finset (Finset V))
    (hd : ∀ C ∈ parts, ∀ D ∈ parts, C ≠ D → Disjoint C D)
    (hw : ∀ C ∈ parts, (4 ≤ G.degree v ∧ G.degree v - 2 ≤ (G.neighborFinset v ∩ C).card)) :
    parts.card * (G.degree v - 2) ≤ G.degree v := by
  classical
  let N := G.neighborFinset v
  have hpair : (parts : Set (Finset V)).PairwiseDisjoint (fun C => N ∩ C) := by
    intro C hC D hD hne
    exact (hd C hC D hD hne).mono inter_subset_right inter_subset_right
  calc
    parts.card * (G.degree v - 2) = ∑ _C ∈ parts, (G.degree v - 2) := by simp
    _ ≤ ∑ C ∈ parts, (N ∩ C).card := sum_le_sum fun C hC => (hw C hC).2
    _ = (parts.biUnion fun C => N ∩ C).card := (card_biUnion hpair).symm
    _ ≤ N.card := card_le_card (by
      intro x hx
      obtain ⟨C, _, hxC⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp hxC).1)
    _ = G.degree v := G.card_neighborFinset_eq_degree v

/-- A degree-four vertex witnesses at most two pairwise disjoint parts.
A vertex of degree at least five witnesses at most one. -/
theorem witness_capacity (v : V) (parts : Finset (Finset V))
    (hd : ∀ C ∈ parts, ∀ D ∈ parts, C ≠ D → Disjoint C D)
    (hw : ∀ C ∈ parts, (4 ≤ G.degree v ∧ G.degree v - 2 ≤ (G.neighborFinset v ∩ C).card)) :
    parts.card ≤ (if G.degree v = 4 then 2 else 0) + (if 5 ≤ G.degree v then 1 else 0) := by
  have budget := neighbor_budget G v parts hd hw
  by_cases h4 : G.degree v = 4
  · rw [h4] at budget ⊢
    norm_num at budget ⊢
    omega
  by_cases h5 : 5 ≤ G.degree v
  · simp only [h4, h5, if_false, if_true, zero_add]
    by_contra! h
    have hmul := Nat.mul_le_mul_right (G.degree v - 2) (show 2 ≤ parts.card by omega)
    omega
  · have he : parts = ∅ := by
      by_contra hn
      obtain ⟨C, hC⟩ := nonempty_iff_ne_empty.mpr hn
      have := (hw C hC).1
      omega
    simp [he]

/-- The closure hypothesis bounds the number of disjoint nonempty proper
cubic-closed parts by twice the number of degree-four vertices plus the
number of vertices of degree at least five. -/
theorem component_bound (boot : (∀ C : Finset V, C.Nonempty → (∃ x, x ∉ C) →
      (∀ ⦃a b : V⦄, a ∈ C → G.Adj a b → G.degree b = 3 → b ∈ C) →
      ∃ v ∉ C, 4 ≤ G.degree v ∧ G.degree v - 2 ≤ (G.neighborFinset v ∩ C).card)) (parts : Finset (Finset V))
    (hd : ∀ C ∈ parts, ∀ D ∈ parts, C ≠ D → Disjoint C D)
    (hc : ∀ C ∈ parts, C.Nonempty ∧ (∃ x, x ∉ C) ∧ (∀ ⦃a b : V⦄, a ∈ C → G.Adj a b → G.degree b = 3 → b ∈ C)) :
    parts.card ≤ 2 * (univ.filter (fun v => G.degree v = 4)).card +
      (univ.filter (fun v => 5 ≤ G.degree v)).card := by
  classical
  let W (v : V) := parts.filter (fun C => (4 ≤ G.degree v ∧ G.degree v - 2 ≤ (G.neighborFinset v ∩ C).card))
  have bound (v : V) : (W v).card ≤
      (if G.degree v = 4 then 2 else 0) + (if 5 ≤ G.degree v then 1 else 0) :=
    witness_capacity G v _ (fun C hC D hD => hd C (mem_filter.mp hC).1 D (mem_filter.mp hD).1)
      (fun C hC => (mem_filter.mp hC).2)
  have cover : parts ⊆ univ.biUnion W := by
    intro C hC
    obtain ⟨hn, hp, hcl⟩ := hc C hC
    obtain ⟨v, _, hw⟩ := boot C hn hp hcl
    exact mem_biUnion.mpr ⟨v, mem_univ _, mem_filter.mpr ⟨hC, hw⟩⟩
  calc
    parts.card ≤ (univ.biUnion W).card := card_le_card cover
    _ ≤ ∑ v, (W v).card := card_biUnion_le
    _ ≤ ∑ v, ((if G.degree v = 4 then 2 else 0) + (if 5 ≤ G.degree v then 1 else 0)) :=
      sum_le_sum fun v _ => bound v
    _ = _ := by simp [sum_add_distrib, ← sum_filter, Nat.mul_comm]

/-- The boundary of a closed part contains two neighbors of the same
external vertex that have no common neighbor inside the part. -/
theorem boundary_pair (boot : (∀ C : Finset V, C.Nonempty → (∃ x, x ∉ C) →
      (∀ ⦃a b : V⦄, a ∈ C → G.Adj a b → G.degree b = 3 → b ∈ C) →
      ∃ v ∉ C, 4 ≤ G.degree v ∧ G.degree v - 2 ≤ (G.neighborFinset v ∩ C).card))
    (codeg : ∀ a b : V, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    (C : Finset V) (hn : C.Nonempty) (hp : ∃ x, x ∉ C) (hc : (∀ ⦃a b : V⦄, a ∈ C → G.Adj a b → G.degree b = 3 → b ∈ C)) :
    ∃ v ∉ C, 4 ≤ G.degree v ∧ ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ G.Adj v a ∧ G.Adj v b ∧
      ∀ u ∈ C, ¬ (G.Adj u a ∧ G.Adj u b) := by
  obtain ⟨v, hv, hd, hb⟩ := boot C hn hp hc
  obtain ⟨a, ha, b, hb', hne⟩ := one_lt_card.mp (show 1 < (G.neighborFinset v ∩ C).card by omega)
  obtain ⟨hva, haC⟩ := mem_inter.mp ha
  obtain ⟨hvb, hbC⟩ := mem_inter.mp hb'
  refine ⟨v, hv, hd, a, haC, b, hbC, hne, (G.mem_neighborFinset v a).mp hva,
    (G.mem_neighborFinset v b).mp hvb, ?_⟩
  rintro u hu ⟨hua, hub⟩
  have hnu : v ≠ u := fun he => hv (he ▸ hu)
  have hcard : 1 < (G.neighborFinset v ∩ G.neighborFinset u).card := one_lt_card.mpr
    ⟨a, mem_inter.mpr ⟨hva, (G.mem_neighborFinset u a).mpr hua⟩, b,
      mem_inter.mpr ⟨hvb, (G.mem_neighborFinset u b).mpr hub⟩, hne⟩
  exact (not_lt_of_ge (codeg v u hnu)) hcard

theorem escaping_cubic (C : Finset V) (h : ¬ (∀ ⦃a b : V⦄, a ∈ C → G.Adj a b → G.degree b = 3 → b ∈ C)) :
    ∃ u ∈ C, ∃ z ∉ C, G.Adj u z ∧ G.degree z = 3 := by
  classical
  by_contra! hn
  apply h
  intro u z hu huz hz
  by_contra hnot
  exact hn u hu z hnot huz hz

/-- Every proper closed neighborhood has an escaping cubic neighbor. In
particular the cubic endpoint of the two-edge path is at distance exactly two. -/
theorem cubic_at_distance_two (boot : (∀ C : Finset V, C.Nonempty → (∃ x, x ∉ C) →
      (∀ ⦃a b : V⦄, a ∈ C → G.Adj a b → G.degree b = 3 → b ∈ C) →
      ∃ v ∉ C, 4 ≤ G.degree v ∧ G.degree v - 2 ≤ (G.neighborFinset v ∩ C).card))
    (codeg : ∀ a b : V, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    (a : V) (proper : ∃ x, x ∉ insert a (G.neighborFinset a)) :
    ∃ b z, G.Adj a b ∧ G.Adj b z ∧ z ≠ a ∧ ¬ G.Adj a z ∧ G.degree z = 3 := by
  let C := insert a (G.neighborFinset a)
  have haC : a ∈ C := mem_insert_self _ _
  have hbad : ¬ (∀ ⦃a b : V⦄, a ∈ C → G.Adj a b → G.degree b = 3 → b ∈ C) := by
    intro hc
    obtain ⟨v, hv, _, x, hx, y, hy, _, hvx, hvy, hcommon⟩ :=
      boundary_pair G boot codeg C ⟨a, haC⟩ proper hc
    have near {w : V} (hw : w ∈ C) (hvw : G.Adj v w) : G.Adj a w := by
      rcases mem_insert.mp hw with rfl | hw'
      · exact (hv (mem_insert_of_mem ((G.mem_neighborFinset _ v).mpr hvw.symm))).elim
      · exact (G.mem_neighborFinset a w).mp hw'
    exact hcommon a haC ⟨near hx hvx, near hy hvy⟩
  obtain ⟨b, hb, z, hz, hbz, hd⟩ := escaping_cubic G C hbad
  have hna : ¬ G.Adj a z := fun h => hz (mem_insert_of_mem ((G.mem_neighborFinset a z).mpr h))
  refine ⟨b, z, ?_, hbz, fun h => hz (h ▸ haC), hna, hd⟩
  rcases mem_insert.mp hb with rfl | hb'
  · exact (hna hbz).elim
  · exact (G.mem_neighborFinset a b).mp hb'

/-- A triangle alone cannot be cubic-closed: each pair of its vertices
already has a common neighbor in the triangle. -/
theorem triangle_escapes (boot : (∀ C : Finset V, C.Nonempty → (∃ x, x ∉ C) →
      (∀ ⦃a b : V⦄, a ∈ C → G.Adj a b → G.degree b = 3 → b ∈ C) →
      ∃ v ∉ C, 4 ≤ G.degree v ∧ G.degree v - 2 ≤ (G.neighborFinset v ∩ C).card))
    (codeg : ∀ a b : V, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (proper : ∃ x, x ∉ ({a, b, c} : Finset V)) :
    ∃ u ∈ ({a, b, c} : Finset V), ∃ z ∉ ({a, b, c} : Finset V), G.Adj u z ∧ G.degree z = 3 := by
  apply escaping_cubic
  intro hc
  let C : Finset V := {a, b, c}
  obtain ⟨_, _, _, x, hx, y, hy, hne, _, _, hcommon⟩ :=
    boundary_pair G boot codeg C ⟨a, by simp [C]⟩ proper hc
  have h1 := hcommon a (by simp [C])
  have h2 := hcommon b (by simp [C])
  have h3 := hcommon c (by simp [C])
  simp only [C, mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    grind [SimpleGraph.adj_comm]

/-- In a graph of minimum degree three with no four-cycle, no closed
neighborhood is the whole graph. -/
theorem proper_neighborhood (hdeg : ∀ u : V, 3 ≤ G.degree u)
    (codeg : ∀ a b : V, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    (a : V) : ∃ x, x ∉ insert a (G.neighborFinset a) := by
  classical
  by_contra! hall
  have hn : (G.neighborFinset a).Nonempty :=
    card_pos.mp (by rw [G.card_neighborFinset_eq_degree]; have := hdeg a; omega)
  obtain ⟨b, hb⟩ := hn
  have hab := (G.mem_neighborFinset a b).mp hb
  have hba := (G.mem_neighborFinset b a).mpr hab.symm
  have hsub : (G.neighborFinset b).erase a ⊆ G.neighborFinset a ∩ G.neighborFinset b := by
    intro x hx
    obtain ⟨hxa, hxb⟩ := mem_erase.mp hx
    exact mem_inter.mpr ⟨(mem_insert.mp (hall x)).resolve_left hxa, hxb⟩
  have h := (card_le_card hsub).trans (codeg a b hab.ne)
  rw [card_erase_of_mem hba, G.card_neighborFinset_eq_degree] at h
  have := hdeg b
  omega

/-- An escaping cubic neighbor of a cubic three-clique forces a second
distinct escaping cubic vertex within two cubic edges of the clique. -/
theorem extend_cubic_clique (boot : (∀ C : Finset V, C.Nonempty → (∃ x, x ∉ C) →
      (∀ ⦃a b : V⦄, a ∈ C → G.Adj a b → G.degree b = 3 → b ∈ C) →
      ∃ v ∉ C, 4 ≤ G.degree v ∧ G.degree v - 2 ≤ (G.neighborFinset v ∩ C).card))
    (codeg : ∀ a b : V, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    (hdeg : ∀ v : V, 3 ≤ G.degree v) (T : Finset V) (hT : T.card = 3)
    (clique : ∀ u ∈ T, ∀ w ∈ T, u ≠ w → G.Adj u w)
    (low : ∀ u ∈ T, G.degree u = 3) {u x : V} (hu : u ∈ T) (hx : x ∉ T)
    (hux : G.Adj u x) :
    ∃ z ∉ insert x T, G.degree z = 3 ∧ ∃ w ∈ insert x T, G.Adj w z := by
  classical
  have hs : insert x (T.erase u) ⊆ G.neighborFinset u := by
    intro w hw
    apply (G.mem_neighborFinset u w).mpr
    rcases mem_insert.mp hw with rfl | hw'
    · exact hux
    · obtain ⟨hne, hwT⟩ := mem_erase.mp hw'
      exact clique u hu w hwT hne.symm
  have hxe : x ∉ T.erase u := fun h => hx (mem_erase.mp h).2
  have hEq : insert x (T.erase u) = G.neighborFinset u := eq_of_subset_of_card_le hs (by
    rw [G.card_neighborFinset_eq_degree, low u hu, card_insert_of_notMem hxe, card_erase_of_mem hu, hT])
  obtain ⟨w, z, huw, hwz, hzu, huz, hdz⟩ :=
    cubic_at_distance_two G boot codeg u (proper_neighborhood G hdeg codeg u)
  have hw : w ∈ insert x (T.erase u) := hEq ▸ (G.mem_neighborFinset u w).mpr huw
  refine ⟨z, ?_, hdz, w, ?_, hwz⟩
  · intro hz
    rcases mem_insert.mp hz with rfl | hzT
    · exact huz hux
    · exact huz (clique u hu z hzT hzu.symm)
  · rcases mem_insert.mp hw with rfl | hw'
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_erase.mp hw').2

/-- Every all-cubic triangle has at least five cubic vertices in its
component of the induced graph on cubic vertices. The two witnesses
outside the triangle come with explicit connecting edges. -/
theorem triangle_five (boot : (∀ C : Finset V, C.Nonempty → (∃ x, x ∉ C) →
      (∀ ⦃a b : V⦄, a ∈ C → G.Adj a b → G.degree b = 3 → b ∈ C) →
      ∃ v ∉ C, 4 ≤ G.degree v ∧ G.degree v - 2 ≤ (G.neighborFinset v ∩ C).card))
    (codeg : ∀ a b : V, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    (hdeg : ∀ v : V, 3 ≤ G.degree v)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (low : ∀ w ∈ ({a, b, c} : Finset V), G.degree w = 3) :
    ∃ x ∉ ({a, b, c} : Finset V), G.degree x = 3 ∧
      (∃ u ∈ ({a, b, c} : Finset V), G.Adj u x) ∧
      ∃ z ∉ insert x ({a, b, c} : Finset V), G.degree z = 3 ∧
        ∃ w ∈ insert x ({a, b, c} : Finset V), G.Adj w z := by
  let T : Finset V := {a, b, c}
  have hT : T.card = 3 := by simp [T, hab.ne, hbc.ne, hca.ne.symm]
  have clique : ∀ u ∈ T, ∀ w ∈ T, u ≠ w → G.Adj u w := by
    intro u hu w hw hne
    simp only [T, mem_insert, mem_singleton] at hu hw
    rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
      grind [SimpleGraph.adj_comm]
  have ha : a ∈ T := by simp [T]
  obtain ⟨v, hv⟩ := proper_neighborhood G hdeg codeg a
  have hvT : v ∉ T := by
    intro h
    by_cases he : v = a
    · exact hv (he ▸ mem_insert_self _ _)
    · exact hv (mem_insert_of_mem ((G.mem_neighborFinset a v).mpr (clique a ha v h (Ne.symm he))))
  obtain ⟨u, hu, x, hx, hux, hd⟩ := triangle_escapes G boot codeg hab hbc hca ⟨v, hvT⟩
  exact ⟨x, hx, hd, ⟨u, hu, hux⟩, extend_cubic_clique G boot codeg hdeg T hT clique low hu hx hux⟩

/-- A cubic vertex belongs to at most one triangle in any graph of codegree
at most one. In the mixed-triangle case their cubic pairs are disjoint. -/
theorem unique_cubic_triangle
    (codeg : ∀ a b : V, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    {a x y u w : V} (ha : G.degree a = 3) (hax : G.Adj a x) (hay : G.Adj a y)
    (hxy : G.Adj x y) (hau : G.Adj a u) (haw : G.Adj a w) (huw : G.Adj u w) :
    ({x, y} : Finset V) = {u, w} := by
  classical
  have uniq {r s t : V} (har : G.Adj a r) (has : G.Adj a s) (hat : G.Adj a t)
      (hrs : G.Adj r s) (hrt : G.Adj r t) : s = t := by
    apply card_le_one.mp (codeg a r har.ne)
    · exact mem_inter.mpr ⟨(G.mem_neighborFinset a s).mpr has, (G.mem_neighborFinset r s).mpr hrs⟩
    · exact mem_inter.mpr ⟨(G.mem_neighborFinset a t).mpr hat, (G.mem_neighborFinset r t).mpr hrt⟩
  by_cases hxu : x = u
  · subst u
    rw [uniq hax hay haw hxy huw]
  by_cases hxw : x = w
  · subst w
    rw [uniq hax hay hau hxy huw.symm, pair_comm]
  by_cases hyu : y = u
  · subst u
    rw [uniq hay hax haw hxy.symm huw, pair_comm]
  by_cases hyw : y = w
  · subst w
    rw [uniq hay hax hau hxy.symm huw.symm]
  have hs : ({x, y, u, w} : Finset V) ⊆ G.neighborFinset a := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> exact (G.mem_neighborFinset _ _).mpr (by assumption)
  have h := card_le_card hs
  rw [G.card_neighborFinset_eq_degree, ha] at h
  simp [hxy.ne, hxu, hxw, hyu, hyw, huw.ne] at h

end Counting

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H2_R1.H2 := by
  intro h1 h2 n G _ hcon hn hmin hfrac hind hnear hapex hcodeg h8 htri hboot hring
  have deg3 (v : Fin n) : 3 ≤ G.degree v := hmin.trans (G.minDegree_le_degree v)
  have dist2 (a : Fin n) := cubic_at_distance_two G hboot hcodeg a
    (proper_neighborhood G deg3 hcodeg a)
  have pack := component_bound G hboot
  by_cases h : ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
      G.degree a = 3 ∧ G.degree b = 3 ∧ G.degree c = 3
  · obtain ⟨a, b, c, hab, hbc, hca, ha, hb, hc⟩ := h
    have low : ∀ w ∈ ({a, b, c} : Finset (Fin n)), G.degree w = 3 := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    exact h1 n G hcon hn hmin hfrac hind hnear hapex hcodeg h8 hboot hring dist2 pack
      ⟨a, b, c, hab, hbc, hca, ha, hb, hc, triangle_five G hboot hcodeg deg3 hab hbc hca low⟩
  · apply h2 n G hcon hn hmin hfrac hind hnear hapex hcodeg h8 htri hboot hring dist2 pack
    · intro a b c hab hbc hca
      by_contra! hlow
      exact h ⟨a, b, c, hab, hbc, hca, by have := deg3 a; omega,
        by have := deg3 b; omega, by have := deg3 c; omega⟩
    · intro a x y u w ha hax hay hxy hau haw huw
      exact unique_cubic_triangle G hcodeg ha hax hay hxy hau haw huw

end OMA.R_Erdos64_erdos_64_R2_H2_R1_H2_R2

