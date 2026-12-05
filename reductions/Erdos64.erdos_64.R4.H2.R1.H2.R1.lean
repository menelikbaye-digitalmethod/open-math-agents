import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1
import Mathlib

/-!
# Girth-stratified collar and Moore reduction of non-bipartite vertex-transitive cubic graphs (Erdős #64)

Step `H2` of `Erdos64.erdos_64.R4.H2.R1` concerns connected bridgeless cubic vertex-transitive
non-bipartite triangle-free `{C4, C8}`-free graphs `G` of even order `|V| ≥ 18` with `|V| ≠ 2^k`,
`|V| ≠ 2p` (`p` prime), and no transitive-commuting involution.

This reduction proves four unconditional structural theorems in Lean 4 and decomposes the branch
into three sharp girth regimes (`H1`: girth `5`, `H2`: girth `6`, `H3`: girth `≥ 7`):

1. **Common-neighbor uniqueness and `10`-vertex `2`-ball decomposition (`common_neighbor_le_one`,
   `exterior_card_ge`)**: from `¬ cycleGraph 4 ⊑ G`, distinct vertices share at most `1` common
   neighbor, and around every vertex `x : V` the non-backtracking `2`-ball `{x} ∪ N(x) ∪ N₂(x)`
   embeds `Unit ⊕ Fin 3 ⊕ (Fin 3 × Bool) ↪ V` (`1 + 3 + 6 = 10` vertices), so at least `|V| - 10`
   vertices (`≥ 8` when `|V| ≥ 18`, and `≥ 14` when `|V| ≥ 24`) lie at distance at least `3` from
   `x`.
2. **Vertex-transitive universal pentagon-collar theorem (`vt_every_vertex_on_c5`,
   `pentagon_collar`)**: when `cycleGraph 5 ⊑ G`, vertex-transitivity places every vertex on a
   `5`-cycle (`∀ v, ∃ c : (cycleGraph 5).Copy G, c 0 = v`), and every `5`-cycle `c` admits a
   canonical `5`-spoke collar `w : Fin 5 ↪ V` disjoint from `c` with no consecutive spoke edges,
   at most one internal diagonal spoke chord (`G.Adj (w i) (w (i + 2))` determines `i` uniquely),
   and external spoke degree at most `2`.
3. **Vertex-transitive universal non-bipartite hexagon-collar theorem (`vt_every_vertex_on_c6`,
   `girth6_hexagon_collar`)**: when `¬ cycleGraph 5 ⊑ G` and `cycleGraph 6 ⊑ G`, every vertex lies
   on a `6`-cycle (`∀ v, ∃ c : (cycleGraph 6).Copy G, c 0 = v`), and every `6`-cycle `c` admits a
   canonical `6`-spoke collar `w : Fin 6 ↪ V` disjoint from `c` such that every internal spoke
   chord is antipodal (`G.Adj (w i) (w j) → j = i + 3`, as `±1` gives `C4` and `±2` gives `C5`),
   at most one antipodal spoke chord exists (`j = i ∨ j = i + 3`, else `C8`), and any two spoke
   neighbors of an external vertex `u` are antipodal (`j = i ∨ j = i + 3`, as `±1` gives `C5` and
   `±2` gives `C8`).
4. **High-girth (`girth ≥ 7`) depth-`3` Moore + twice-prime bound `24 ≤ |V|`
   (`girth7_order_ge_24`)**: when `¬ cycleGraph 5 ⊑ G` and `¬ cycleGraph 6 ⊑ G`, expanding
   non-backtracking walks of length `≤ 3` from any root `x : V` constructs an explicit injection
   `Unit ⊕ Fin 3 ⊕ (Fin 3 × Bool) ⊕ (Fin 3 × Bool × Bool) → V` (`1 + 3 + 6 + 12 = 22` vertices;
   any collision produces `C3`, `C4`, `C5`, or `C6`), proving `22 ≤ |V|`. Excluding `22 = 2 · 11`
   (`11` prime) with `Even |V|` upgrades the lower bound to `24 ≤ |V|`.
-/

namespace OMA.R_Erdos64_erdos_64_R4_H2_R1_H2_R1

open SimpleGraph Finset Function

section DecidableHelpers

private lemma fin3_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

private lemma fin5_cases (i j : Fin 5) :
    j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ j = i + 4 := by
  decide +revert

private lemma fin5_c_adj (i : Fin 5) :
    (cycleGraph 5).Adj i (i + 1) ∧ (cycleGraph 5).Adj i (i + 4) := by
  decide +revert

private lemma fin5_eqs (i : Fin 5) :
    (i + 4 + 1 = i) ∧ (i + 3 + 2 = i) ∧ (i + 3 + 4 = i + 2) ∧ (i + 4 + 3 = i + 2) := by
  decide +revert

private lemma fin5_ne0 (i a : Fin 5) (ha : a ≠ 0) : i ≠ i + a := by
  decide +revert

private lemma fin5_add_ne (i a b : Fin 5) (hab : a ≠ b) : i + a ≠ i + b := by
  decide +revert

private lemma fin5_indep_le_two :
    ∀ S : Finset (Fin 5), (∀ i : Fin 5, ¬ (i ∈ S ∧ i + 1 ∈ S)) → S.card ≤ 2 := by
  decide

private lemma fin6_cycle_step : ∀ i : Fin 6, (cycleGraph 6).Adj i (i + 1) := by decide

private lemma fin6_cases_diff :
    ∀ i j : Fin 6, j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ j = i + 4 ∨ j = i + 5 := by
  decide

private lemma fin6_step_ne : ∀ i : Fin 6, i + 1 ≠ i + 5 := by decide

private lemma fin6_add_five_add_one : ∀ i : Fin 6, i + 5 + 1 = i := by decide

private lemma fin6_add_four_add_two : ∀ i : Fin 6, i + 4 + 2 = i := by decide

private lemma fin6_add_five_add_four : ∀ i : Fin 6, i + 5 + 4 = i + 3 := by decide

private lemma fin6_add_one_add_three : ∀ i : Fin 6, i + 1 + 3 = i + 4 := by decide

private lemma fin6_add_two_add_three : ∀ i : Fin 6, i + 2 + 3 = i + 5 := by decide

private lemma fin6_add_four_add_three : ∀ i : Fin 6, i + 4 + 3 = i + 1 := by decide

private lemma fin6_add_five_add_three : ∀ i : Fin 6, i + 5 + 3 = i + 2 := by decide

private lemma fin6_ne_add_one : ∀ k : Fin 6, k ≠ k + 1 := by decide

private lemma fin6_ne_add_two : ∀ k : Fin 6, k ≠ k + 2 := by decide

private lemma fin6_ne_add_three : ∀ k : Fin 6, k ≠ k + 3 := by decide

private lemma fin6_ne_add_four : ∀ k : Fin 6, k ≠ k + 4 := by decide

private lemma fin6_arc4_distinct :
    ∀ k : Fin 6,
      k ≠ k + 1 ∧ k ≠ k + 2 ∧ k ≠ k + 3 ∧ k + 1 ≠ k + 2 ∧ k + 1 ≠ k + 3 ∧ k + 2 ≠ k + 3 := by
  decide

private lemma fin6_arc4_rev_distinct :
    ∀ k : Fin 6,
      k + 4 ≠ k + 5 ∧ k + 4 ≠ k ∧ k + 5 ≠ k := by
  decide

private lemma fin6_antipodal_distinct :
    ∀ k : Fin 6,
      k ≠ k + 3 ∧ k ≠ k + 4 ∧ k ≠ k + 1 ∧ k + 3 ≠ k + 4 ∧ k + 3 ≠ k + 1 ∧ k + 4 ≠ k + 1 := by
  decide

private lemma fin6_arc5_distinct :
    ∀ k : Fin 6,
      k ≠ k + 5 ∧ k ≠ k + 4 ∧ k ≠ k + 3 ∧ k ≠ k + 2 ∧
      k + 5 ≠ k + 4 ∧ k + 5 ≠ k + 3 ∧ k + 5 ≠ k + 2 ∧
      k + 4 ≠ k + 3 ∧ k + 4 ≠ k + 2 ∧ k + 3 ≠ k + 2 := by
  decide

private lemma card_ball10 : Fintype.card (Unit ⊕ Fin 3 ⊕ (Fin 3 × Bool)) = 10 := by decide

private lemma card_tree22 :
    Fintype.card (Unit ⊕ Fin 3 ⊕ (Fin 3 × Bool) ⊕ (Fin 3 × Bool × Bool)) = 22 := by
  decide

private lemma prime_11 : Nat.Prime 11 := by decide

end DecidableHelpers

open scoped Classical

/-- Pentagon branch (`girth = 5`): connected bridgeless cubic vertex-transitive non-bipartite
graphs of even order `|V| ≥ 18` (not `2^k` or `2p`, with no transitive-commuting involution)
avoiding `C3`, `C4`, `C8`, with at most one common neighbor, at least `8` vertices at distance
`≥ 3` from each vertex, every vertex on a `5`-cycle, and the universal pentagon-collar invariant. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ x, G.degree x = 3) →
    (∀ x y, ∃ g : G ≃g G, g x = y) →
    ¬ G.IsBipartite →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    (¬ cycleGraph 4 ⊑ G) →
    cycleGraph 5 ⊑ G →
    (¬ cycleGraph 8 ⊑ G) →
    (∀ x : V, 8 ≤ (univ.filter (fun y : V =>
      y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y))).card) →
    (∀ v : V, ∃ c : (cycleGraph 5).Copy G, c 0 = v) →
    (∀ c : (cycleGraph 5).Copy G, ∃ w : Fin 5 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i, ¬ G.Adj (w i) (w (i + 1))) ∧
      (∀ i j : Fin 5, G.Adj (w i) (w (i + 2)) → G.Adj (w j) (w (j + 2)) → i = j) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        (univ.filter (fun i : Fin 5 => G.Adj u (w i))).card ≤ 2)) →
    Even (Fintype.card V) →
    18 ≤ Fintype.card V →
    (∀ k : ℕ, Fintype.card V ≠ 2 ^ k) →
    (∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p) →
    (¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
      (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

/-- Hexagon branch (`girth = 6`): connected bridgeless cubic vertex-transitive non-bipartite
graphs of even order `|V| ≥ 18` (not `2^k` or `2p`, with no transitive-commuting involution)
avoiding `C3`, `C4`, `C5`, `C8`, with at most one common neighbor, at least `8` vertices at
distance `≥ 3` from each vertex, every vertex on a `6`-cycle, and the universal girth-`6`
hexagon-collar invariant. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ x, G.degree x = 3) →
    (∀ x y, ∃ g : G ≃g G, g x = y) →
    ¬ G.IsBipartite →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 5 ⊑ G) →
    cycleGraph 6 ⊑ G →
    (¬ cycleGraph 8 ⊑ G) →
    (∀ x : V, 8 ≤ (univ.filter (fun y : V =>
      y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y))).card) →
    (∀ v : V, ∃ c : (cycleGraph 6).Copy G, c 0 = v) →
    (∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w j) → j = i + 3) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w (i + 3)) → G.Adj (w j) (w (j + 3)) → j = i ∨ j = i + 3) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3)) →
    Even (Fintype.card V) →
    18 ≤ Fintype.card V →
    (∀ k : ℕ, Fintype.card V ≠ 2 ^ k) →
    (∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p) →
    (¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
      (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

/-- High-girth branch (`girth ≥ 7`): connected bridgeless cubic vertex-transitive non-bipartite
graphs of even order `|V| ≥ 24` (not `2^k` or `2p`, with no transitive-commuting involution)
avoiding `C3`, `C4`, `C5`, `C6`, `C8`, with at most one common neighbor and at least `14` vertices
at distance `≥ 3` from every vertex. -/
def H3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ x, G.degree x = 3) →
    (∀ x y, ∃ g : G ≃g G, g x = y) →
    ¬ G.IsBipartite →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 5 ⊑ G) →
    (¬ cycleGraph 6 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) →
    (∀ x : V, 14 ≤ (univ.filter (fun y : V =>
      y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y))).card) →
    Even (Fintype.card V) →
    24 ≤ Fintype.card V →
    (∀ k : ℕ, Fintype.card V ≠ 2 ^ k) →
    (∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p) →
    (¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
      (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

section StructuralProofs

/- ### Cycle and neighborhood primitives -/

private lemma nodup_five {X : Type*} {v0 v1 v2 v3 v4 : X}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4)
    (h34 : v3 ≠ v4) :
    ([v0, v1, v2, v3, v4] : List X).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  exact ⟨⟨h01, h02, h03, h04⟩, ⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩

private lemma nodup_six {X : Type*} {v0 v1 v2 v3 v4 v5 : X}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4) (h05 : v0 ≠ v5)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h15 : v1 ≠ v5)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h25 : v2 ≠ v5)
    (h34 : v3 ≠ v4) (h35 : v3 ≠ v5)
    (h45 : v4 ≠ v5) :
    ([v0, v1, v2, v3, v4, v5] : List X).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  exact ⟨⟨h01, h02, h03, h04, h05⟩, ⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45⟩

private lemma nodup_eight {X : Type*} {v0 v1 v2 v3 v4 v5 v6 v7 : X}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4)
    (h05 : v0 ≠ v5) (h06 : v0 ≠ v6) (h07 : v0 ≠ v7)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h15 : v1 ≠ v5)
    (h16 : v1 ≠ v6) (h17 : v1 ≠ v7)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h25 : v2 ≠ v5) (h26 : v2 ≠ v6) (h27 : v2 ≠ v7)
    (h34 : v3 ≠ v4) (h35 : v3 ≠ v5) (h36 : v3 ≠ v6) (h37 : v3 ≠ v7)
    (h45 : v4 ≠ v5) (h46 : v4 ≠ v6) (h47 : v4 ≠ v7)
    (h56 : v5 ≠ v6) (h57 : v5 ≠ v7)
    (h67 : v6 ≠ v7) :
    ([v0, v1, v2, v3, v4, v5, v6, v7] : List X).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  exact ⟨⟨h01, h02, h03, h04, h05, h06, h07⟩,
    ⟨h12, h13, h14, h15, h16, h17⟩,
    ⟨h23, h24, h25, h26, h27⟩,
    ⟨h34, h35, h36, h37⟩,
    ⟨h45, h46, h47⟩,
    ⟨h56, h57⟩,
    h67⟩

private lemma copy_five {V : Type*} (G : SimpleGraph V)
    (v0 v1 v2 v3 v4 : V)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3)
    (e34 : G.Adj v3 v4) (e40 : G.Adj v4 v0)
    (hnd : ([v0, v1, v2, v3, v4] : List V).Nodup) :
    cycleGraph 5 ⊑ G := by
  have hring := OMA.R_Erdos64_erdos_64_R4.cycle_of_ring G [v0, v1, v2, v3, v4]
    (by simp) hnd (by simp [e01, e12, e23, e34]) (by simpa using e40)
  simpa using hring

private lemma copy_six {V : Type*} (G : SimpleGraph V)
    (v0 v1 v2 v3 v4 v5 : V)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3)
    (e34 : G.Adj v3 v4) (e45 : G.Adj v4 v5) (e50 : G.Adj v5 v0)
    (hnd : ([v0, v1, v2, v3, v4, v5] : List V).Nodup) :
    cycleGraph 6 ⊑ G := by
  have hring := OMA.R_Erdos64_erdos_64_R4.cycle_of_ring G [v0, v1, v2, v3, v4, v5]
    (by simp) hnd (by simp [e01, e12, e23, e34, e45]) (by simpa using e50)
  simpa using hring

private lemma copy_eight {V : Type*} (G : SimpleGraph V)
    (v0 v1 v2 v3 v4 v5 v6 v7 : V)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3) (e34 : G.Adj v3 v4)
    (e45 : G.Adj v4 v5) (e56 : G.Adj v5 v6) (e67 : G.Adj v6 v7) (e70 : G.Adj v7 v0)
    (hnd : ([v0, v1, v2, v3, v4, v5, v6, v7] : List V).Nodup) :
    cycleGraph 8 ⊑ G := by
  have hring := OMA.R_Erdos64_erdos_64_R4.cycle_of_ring G [v0, v1, v2, v3, v4, v5, v6, v7]
    (by simp) hnd (by simp [e01, e12, e23, e34, e45, e56, e67]) (by simpa using e70)
  simpa using hring

/- ### Part 1: Common-neighbor uniqueness and 10-vertex 2-ball decomposition -/

private lemma common_neighbor_le_one {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hc4 : ¬ cycleGraph 4 ⊑ G) :
    ∀ a b : V, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1 := by
  intro a b hab
  refine Finset.card_le_one.mpr (fun x hx y hy => ?_)
  by_contra hxy
  have hax : G.Adj a x := (G.mem_neighborFinset a x).mp (Finset.mem_inter.mp hx).1
  have hbx : G.Adj b x := (G.mem_neighborFinset b x).mp (Finset.mem_inter.mp hx).2
  have hay : G.Adj a y := (G.mem_neighborFinset a y).mp (Finset.mem_inter.mp hy).1
  have hby : G.Adj b y := (G.mem_neighborFinset b y).mp (Finset.mem_inter.mp hy).2
  exact hc4 (OMA.R_Erdos64_erdos_64_R4.square_of_four hax hbx.symm hby hay.symm hab hxy)

private lemma common_unique {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (pair : ∀ a b : V, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1)
    {a b x y : V} (hab : a ≠ b)
    (hax : G.Adj a x) (hbx : G.Adj b x) (hay : G.Adj a y) (hby : G.Adj b y) : x = y := by
  have hx : x ∈ (G.neighborFinset a) ∩ G.neighborFinset b :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a x).mpr hax, (G.mem_neighborFinset b x).mpr hbx⟩
  have hy : y ∈ (G.neighborFinset a) ∩ G.neighborFinset b :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a y).mpr hay, (G.mem_neighborFinset b y).mpr hby⟩
  exact Finset.card_le_one.mp (pair a b hab) x hx y hy

private lemma two_other_neighbors_complete {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ z, G.degree z = 3) {p v : V} (hpv : G.Adj p v) :
    ∃ f : Bool → V,
      (∀ bit, G.Adj v (f bit)) ∧
      (∀ bit, f bit ≠ p) ∧
      f false ≠ f true ∧
      ∀ z, G.Adj v z → z ≠ p → z = f false ∨ z = f true := by
  have hcard : ((G.neighborFinset v).erase p).card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset v p).mpr hpv.symm),
      card_neighborFinset_eq_degree, hdeg v]
  obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hcard
  have ha : a ≠ p ∧ a ∈ G.neighborFinset v := Finset.mem_erase.mp (by rw [heq]; simp)
  have hb : b ≠ p ∧ b ∈ G.neighborFinset v := Finset.mem_erase.mp (by rw [heq]; simp)
  refine ⟨fun bit => if bit then b else a, ?_, ?_, hab, ?_⟩
  · intro bit
    cases bit
    · exact (G.mem_neighborFinset v a).mp ha.2
    · exact (G.mem_neighborFinset v b).mp hb.2
  · intro bit
    cases bit
    · exact ha.1
    · exact hb.1
  · intro z hvz hzp
    have hm : z ∈ (G.neighborFinset v).erase p :=
      Finset.mem_erase.mpr ⟨hzp, (G.mem_neighborFinset v z).mpr hvz⟩
    rw [heq] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm

private lemma exterior_card_ge {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ z, G.degree z = 3)
    (x : V) :
    Fintype.card V ≤ 10 + (Finset.univ.filter (fun y : V =>
      y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y))).card := by
  have hcard_nx : (G.neighborFinset x).card = 3 := by
    rw [card_neighborFinset_eq_degree, hdeg x]
  obtain ⟨u0, u1, u2, hu01, hu02, hu12, hNx⟩ := Finset.card_eq_three.mp hcard_nx
  let u : Fin 3 → V := fun i => if i = 0 then u0 else if i = 1 then u1 else u2
  have hu_adj : ∀ i : Fin 3, G.Adj x (u i) := by
    intro i
    have hm : u i ∈ G.neighborFinset x := by
      rw [hNx]
      rcases fin3_cases i with rfl | rfl | rfl <;> simp [u]
    exact (G.mem_neighborFinset x (u i)).mp hm
  have hu_cover : ∀ z : V, G.Adj x z → ∃ i : Fin 3, z = u i := by
    intro z hxz
    have hm : z ∈ G.neighborFinset x := (G.mem_neighborFinset x z).mpr hxz
    rw [hNx] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  let s : Fin 3 → Bool → V :=
    fun i => Classical.choose (two_other_neighbors_complete hdeg (hu_adj i))
  have hs_cover : ∀ i z, G.Adj (u i) z → z ≠ x → z = s i false ∨ z = s i true :=
    fun i => (Classical.choose_spec (two_other_neighbors_complete hdeg (hu_adj i))).2.2.2
  let ballMap : Unit ⊕ Fin 3 ⊕ (Fin 3 × Bool) → V := fun t =>
    match t with
    | Sum.inl _ => x
    | Sum.inr (Sum.inl i) => u i
    | Sum.inr (Sum.inr p) => s p.1 p.2
  let B2 : Finset V := Finset.univ.image ballMap
  let R : Finset V := Finset.univ.filter (fun y : V =>
    y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y))
  have hB2_le10 : B2.card ≤ 10 := by
    calc B2.card ≤ (Finset.univ : Finset (Unit ⊕ Fin 3 ⊕ (Fin 3 × Bool))).card :=
          Finset.card_image_le
      _ = 10 := by rw [Finset.card_univ, card_ball10]
  have hcov : Finset.univ ⊆ B2 ∪ R := by
    intro y _
    by_cases hyx : y = x
    · subst hyx
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Sum.inl (), Finset.mem_univ _, rfl⟩)
    · by_cases hxy : G.Adj x y
      · obtain ⟨i, rfl⟩ := hu_cover y hxy
        exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨Sum.inr (Sum.inl i), Finset.mem_univ _, rfl⟩)
      · by_cases h2 : ∃ b, G.Adj x b ∧ G.Adj b y
        · obtain ⟨b, hxb, hby⟩ := h2
          obtain ⟨i, rfl⟩ := hu_cover b hxb
          rcases hs_cover i y hby hyx with rfl | rfl
          · exact Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨Sum.inr (Sum.inr (i, false)), Finset.mem_univ _, rfl⟩)
          · exact Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨Sum.inr (Sum.inr (i, true)), Finset.mem_univ _, rfl⟩)
        · push Not at h2
          exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyx, hxy, fun b hb => h2 b hb.1 hb.2⟩)
  have hle_tot : Fintype.card V ≤ B2.card + R.card := by
    calc Fintype.card V = (Finset.univ : Finset V).card := rfl
      _ ≤ (B2 ∪ R).card := Finset.card_le_card hcov
      _ ≤ B2.card + R.card := Finset.card_union_le B2 R
  change Fintype.card V ≤ 10 + R.card
  omega

/- ### Part 2: Vertex-transitive universal pentagon-collar theorem -/

private lemma vt_every_vertex_on_cycle {V : Type} {G : SimpleGraph V} {m : ℕ} [NeZero m]
    (hvt : ∀ x y : V, ∃ g : G ≃g G, g x = y) (hcm : cycleGraph m ⊑ G) :
    ∀ v : V, ∃ c : (cycleGraph m).Copy G, c 0 = v := by
  obtain ⟨c0⟩ := hcm
  intro v
  obtain ⟨g, hgv⟩ := hvt (c0 0) v
  exact ⟨g.toCopy.comp c0, hgv⟩

private lemma pentagon_collar {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (tri : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (pair : ∀ a b : V, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1)
    (no8 : ¬ cycleGraph 8 ⊑ G)
    (c : (cycleGraph 5).Copy G) :
    ∃ w : Fin 5 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i, ¬ G.Adj (w i) (w (i + 1))) ∧
      (∀ i j : Fin 5, G.Adj (w i) (w (i + 2)) → G.Adj (w j) (w (j + 2)) → i = j) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        (univ.filter (fun i : Fin 5 => G.Adj u (w i))).card ≤ 2) := by
  have c_step : ∀ i : Fin 5, G.Adj (c i) (c (i + 1)) :=
    fun i => c.toHom.map_adj (fin5_c_adj i).1
  have c_prev : ∀ i : Fin 5, G.Adj (c i) (c (i + 4)) :=
    fun i => c.toHom.map_adj (fin5_c_adj i).2
  have c_chord_free : ∀ i j : Fin 5, G.Adj (c i) (c j) → j = i + 1 ∨ j = i + 4 := by
    intro i j hij
    rcases fin5_cases i j with rfl | rfl | rfl | rfl | rfl
    · exact (hij.ne rfl).elim
    · exact Or.inl rfl
    · exact (tri (c i) (c (i + 1)) (c (i + 2)) (c_step i)
        (by simpa [add_assoc] using c_step (i + 1)) hij.symm).elim
    · have h34 : G.Adj (c (i + 3)) (c (i + 4)) := by simpa [add_assoc] using c_step (i + 3)
      exact (tri (c (i + 3)) (c (i + 4)) (c i) h34 (c_prev i).symm hij).elim
    · exact Or.inr rfl
  have hex_w : ∀ i : Fin 5,
      (((G.neighborFinset (c i)).erase (c (i + 1))).erase (c (i + 4))).Nonempty := by
    intro i
    have hne14 : c (i + 4) ≠ c (i + 1) := fun h =>
      fin5_add_ne i 4 1 (by decide) (c.injective h)
    have hm1 : c (i + 1) ∈ G.neighborFinset (c i) := (G.mem_neighborFinset _ _).mpr (c_step i)
    have hm4 : c (i + 4) ∈ (G.neighborFinset (c i)).erase (c (i + 1)) :=
      Finset.mem_erase.mpr ⟨hne14, (G.mem_neighborFinset _ _).mpr (c_prev i)⟩
    have hcard : (((G.neighborFinset (c i)).erase (c (i + 1))).erase (c (i + 4))).card = 1 := by
      rw [Finset.card_erase_of_mem hm4, Finset.card_erase_of_mem hm1,
        G.card_neighborFinset_eq_degree, hdeg (c i)]
    exact Finset.card_pos.mp (by omega)
  let wFun : Fin 5 → V := fun i => (hex_w i).choose
  have hw_spec : ∀ i : Fin 5, wFun i ≠ c (i + 4) ∧ wFun i ≠ c (i + 1) ∧ G.Adj (c i) (wFun i) := by
    intro i
    have hm := (hex_w i).choose_spec
    obtain ⟨hne4, hm'⟩ := Finset.mem_erase.mp hm
    obtain ⟨hne1, hmn⟩ := Finset.mem_erase.mp hm'
    exact ⟨hne4, hne1, (G.mem_neighborFinset _ _).mp hmn⟩
  have hcw : ∀ i j : Fin 5, c i ≠ wFun j := by
    intro i j h
    obtain ⟨hne4, hne1, hadj⟩ := hw_spec j
    rcases c_chord_free j i (h ▸ hadj) with rfl | rfl
    · exact hne1 h.symm
    · exact hne4 h.symm
  have hw_only_c : ∀ i j : Fin 5, G.Adj (wFun i) (c j) → j = i := by
    intro i j hadj
    rcases fin5_cases i j with rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact (tri (c i) (c (i + 1)) (wFun i) (c_step i) hadj.symm (hw_spec i).2.2.symm).elim
    · have hc_ne : c i ≠ c (i + 2) := fun h => fin5_ne0 i 2 (by decide) (c.injective h)
      have h12 : G.Adj (c (i + 2)) (c (i + 1)) := by
        have := (c_step (i + 1)).symm
        simpa [add_assoc] using this
      have heq := common_unique pair hc_ne (c_step i) h12 (hw_spec i).2.2 hadj.symm
      exact (hcw (i + 1) i heq).elim
    · have hc_ne : c (i + 3) ≠ c i := fun h => (fin5_ne0 i 3 (by decide)).symm (c.injective h)
      have h34 : G.Adj (c (i + 3)) (c (i + 4)) := by simpa [add_assoc] using c_step (i + 3)
      have heq := common_unique pair hc_ne h34 (c_prev i) hadj.symm (hw_spec i).2.2
      exact (hcw (i + 4) i heq).elim
    · exact (tri (c (i + 4)) (c i) (wFun i) (c_prev i).symm
        (hw_spec i).2.2 hadj).elim
  have hw_inj : Injective wFun := by
    intro i j hij
    exact (hw_only_c i j (hij ▸ (hw_spec j).2.2.symm)).symm
  let w : Fin 5 ↪ V := ⟨wFun, hw_inj⟩
  have hw_adj : ∀ i : Fin 5, G.Adj (c i) (w i) := fun i => (hw_spec i).2.2
  have hcw' : ∀ i j : Fin 5, c i ≠ w j := hcw
  have hw_no_consec : ∀ i : Fin 5, ¬ G.Adj (w i) (w (i + 1)) := by
    intro i hadj
    have hne : c i ≠ w (i + 1) := hcw' i (i + 1)
    have heq := common_unique pair hne (c_step i) (hw_adj (i + 1)).symm (hw_adj i) hadj.symm
    exact hcw' (i + 1) i heq
  have c_idx_ne : ∀ a b : Fin 5, a ≠ b → c a ≠ c b := fun a b h heq => h (c.injective heq)
  have w_idx_ne : ∀ a b : Fin 5, a ≠ b → w a ≠ w b := fun a b h heq => h (w.injective heq)
  have adj_chords_c8 : ∀ i : Fin 5,
      G.Adj (w i) (w (i + 2)) → G.Adj (w (i + 2)) (w (i + 4)) → False := by
    intro i h02 h24
    apply no8
    have h01 : G.Adj (c i) (c (i + 1)) := c_step i
    have h12 : G.Adj (c (i + 1)) (c (i + 2)) := by simpa [add_assoc] using c_step (i + 1)
    have h23 : G.Adj (c (i + 2)) (c (i + 3)) := by simpa [add_assoc] using c_step (i + 2)
    have h34 : G.Adj (c (i + 3)) (c (i + 4)) := by simpa [add_assoc] using c_step (i + 3)
    apply copy_eight G (w i) (c i) (c (i + 1)) (c (i + 2)) (c (i + 3)) (c (i + 4))
      (w (i + 4)) (w (i + 2))
      (hw_adj i).symm h01 h12 h23 h34 (hw_adj (i + 4)) h24.symm h02.symm
    exact nodup_eight
      (hcw' i i).symm (hcw' (i + 1) i).symm (hcw' (i + 2) i).symm (hcw' (i + 3) i).symm
      (hcw' (i + 4) i).symm (w_idx_ne i (i + 4) (fin5_ne0 i 4 (by decide)))
      (w_idx_ne i (i + 2) (fin5_ne0 i 2 (by decide)))
      (c_idx_ne i (i + 1) (fin5_ne0 i 1 (by decide)))
      (c_idx_ne i (i + 2) (fin5_ne0 i 2 (by decide)))
      (c_idx_ne i (i + 3) (fin5_ne0 i 3 (by decide)))
      (c_idx_ne i (i + 4) (fin5_ne0 i 4 (by decide)))
      (hcw' i (i + 4)) (hcw' i (i + 2))
      (c_idx_ne (i + 1) (i + 2) (fin5_add_ne i 1 2 (by decide)))
      (c_idx_ne (i + 1) (i + 3) (fin5_add_ne i 1 3 (by decide)))
      (c_idx_ne (i + 1) (i + 4) (fin5_add_ne i 1 4 (by decide)))
      (hcw' (i + 1) (i + 4)) (hcw' (i + 1) (i + 2))
      (c_idx_ne (i + 2) (i + 3) (fin5_add_ne i 2 3 (by decide)))
      (c_idx_ne (i + 2) (i + 4) (fin5_add_ne i 2 4 (by decide)))
      (hcw' (i + 2) (i + 4)) (hcw' (i + 2) (i + 2))
      (c_idx_ne (i + 3) (i + 4) (fin5_add_ne i 3 4 (by decide)))
      (hcw' (i + 3) (i + 4)) (hcw' (i + 3) (i + 2))
      (hcw' (i + 4) (i + 4)) (hcw' (i + 4) (i + 2))
      (w_idx_ne (i + 4) (i + 2) (fin5_add_ne i 4 2 (by decide)))
  have cross_chords_c8 : ∀ i : Fin 5,
      G.Adj (w i) (w (i + 2)) → G.Adj (w (i + 1)) (w (i + 3)) → False := by
    intro i h02 h13
    apply no8
    have h23 : G.Adj (c (i + 2)) (c (i + 3)) := by simpa [add_assoc] using c_step (i + 2)
    have h10 : G.Adj (c (i + 1)) (c i) := (c_step i).symm
    apply copy_eight G (w i) (w (i + 2)) (c (i + 2)) (c (i + 3)) (w (i + 3)) (w (i + 1))
      (c (i + 1)) (c i)
      h02 (hw_adj (i + 2)).symm h23 (hw_adj (i + 3)) h13.symm (hw_adj (i + 1)).symm h10 (hw_adj i)
    exact nodup_eight
      (w_idx_ne i (i + 2) (fin5_ne0 i 2 (by decide))) (hcw' (i + 2) i).symm (hcw' (i + 3) i).symm
      (w_idx_ne i (i + 3) (fin5_ne0 i 3 (by decide)))
      (w_idx_ne i (i + 1) (fin5_ne0 i 1 (by decide)))
      (hcw' (i + 1) i).symm (hcw' i i).symm
      (hcw' (i + 2) (i + 2)).symm (hcw' (i + 3) (i + 2)).symm
      (w_idx_ne (i + 2) (i + 3) (fin5_add_ne i 2 3 (by decide)))
      (w_idx_ne (i + 2) (i + 1) (fin5_add_ne i 2 1 (by decide)))
      (hcw' (i + 1) (i + 2)).symm (hcw' i (i + 2)).symm
      (c_idx_ne (i + 2) (i + 3) (fin5_add_ne i 2 3 (by decide)))
      (hcw' (i + 2) (i + 3)) (hcw' (i + 2) (i + 1))
      (c_idx_ne (i + 2) (i + 1) (fin5_add_ne i 2 1 (by decide)))
      (c_idx_ne (i + 2) i (fin5_ne0 i 2 (by decide)).symm)
      (hcw' (i + 3) (i + 3)) (hcw' (i + 3) (i + 1))
      (c_idx_ne (i + 3) (i + 1) (fin5_add_ne i 3 1 (by decide)))
      (c_idx_ne (i + 3) i (fin5_ne0 i 3 (by decide)).symm)
      (w_idx_ne (i + 3) (i + 1) (fin5_add_ne i 3 1 (by decide)))
      (hcw' (i + 1) (i + 3)).symm (hcw' i (i + 3)).symm
      (hcw' (i + 1) (i + 1)).symm (hcw' i (i + 1)).symm
      (c_idx_ne (i + 1) i (fin5_ne0 i 1 (by decide)).symm)
  have hw_chord_uniq : ∀ i j : Fin 5,
      G.Adj (w i) (w (i + 2)) → G.Adj (w j) (w (j + 2)) → i = j := by
    intro i j hi hj
    rcases fin5_cases i j with rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact (cross_chords_c8 i hi (by simpa [add_assoc] using hj)).elim
    · exact (adj_chords_c8 i hi (by simpa [add_assoc] using hj)).elim
    · have h30 : G.Adj (w (i + 3)) (w (i + 3 + 2)) := hj
      have h02 : G.Adj (w (i + 3 + 2)) (w (i + 3 + 4)) := by
        rw [(fin5_eqs i).2.1, (fin5_eqs i).2.2.1]
        exact hi
      exact (adj_chords_c8 (i + 3) h30 h02).elim
    · have h41 : G.Adj (w (i + 4)) (w (i + 4 + 2)) := hj
      have h13 : G.Adj (w (i + 4 + 1)) (w (i + 4 + 3)) := by
        rw [(fin5_eqs i).1, (fin5_eqs i).2.2.2]
        exact hi
      exact (cross_chords_c8 (i + 4) h41 h13).elim
  have hu_le_two : ∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
      (univ.filter (fun i : Fin 5 => G.Adj u (w i))).card ≤ 2 := by
    intro u huc huw
    apply fin5_indep_le_two
    rintro i ⟨hi1, hi2⟩
    have hu1 : G.Adj u (w i) := (Finset.mem_filter.mp hi1).2
    have hu2 : G.Adj u (w (i + 1)) := (Finset.mem_filter.mp hi2).2
    apply no8
    have h04 : G.Adj (c i) (c (i + 4)) := c_prev i
    have h43 : G.Adj (c (i + 4)) (c (i + 3)) := by
      have := (c_step (i + 3)).symm; simpa [add_assoc] using this
    have h32 : G.Adj (c (i + 3)) (c (i + 2)) := by
      have := (c_step (i + 2)).symm; simpa [add_assoc] using this
    have h21 : G.Adj (c (i + 2)) (c (i + 1)) := by
      have := (c_step (i + 1)).symm; simpa [add_assoc] using this
    apply copy_eight G u (w i) (c i) (c (i + 4)) (c (i + 3)) (c (i + 2)) (c (i + 1)) (w (i + 1))
      hu1 (hw_adj i).symm h04 h43 h32 h21 (hw_adj (i + 1)) hu2.symm
    exact nodup_eight
      (huw i) (huc i) (huc (i + 4)) (huc (i + 3)) (huc (i + 2)) (huc (i + 1)) (huw (i + 1))
      (hcw' i i).symm (hcw' (i + 4) i).symm (hcw' (i + 3) i).symm (hcw' (i + 2) i).symm
      (hcw' (i + 1) i).symm (w_idx_ne i (i + 1) (fin5_ne0 i 1 (by decide)))
      (c_idx_ne i (i + 4) (fin5_ne0 i 4 (by decide)))
      (c_idx_ne i (i + 3) (fin5_ne0 i 3 (by decide)))
      (c_idx_ne i (i + 2) (fin5_ne0 i 2 (by decide)))
      (c_idx_ne i (i + 1) (fin5_ne0 i 1 (by decide)))
      (hcw' i (i + 1))
      (c_idx_ne (i + 4) (i + 3) (fin5_add_ne i 4 3 (by decide)))
      (c_idx_ne (i + 4) (i + 2) (fin5_add_ne i 4 2 (by decide)))
      (c_idx_ne (i + 4) (i + 1) (fin5_add_ne i 4 1 (by decide)))
      (hcw' (i + 4) (i + 1))
      (c_idx_ne (i + 3) (i + 2) (fin5_add_ne i 3 2 (by decide)))
      (c_idx_ne (i + 3) (i + 1) (fin5_add_ne i 3 1 (by decide)))
      (hcw' (i + 3) (i + 1))
      (c_idx_ne (i + 2) (i + 1) (fin5_add_ne i 2 1 (by decide)))
      (hcw' (i + 2) (i + 1))
      (hcw' (i + 1) (i + 1))
  exact ⟨w, hcw', hw_adj, hw_no_consec, hw_chord_uniq, hu_le_two⟩

/- ### Part 3: Universal non-bipartite girth-6 hexagon-collar theorem -/

private lemma girth6_hexagon_collar {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ x, G.degree x = 3)
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ¬ cycleGraph 4 ⊑ G) (hc5 : ¬ cycleGraph 5 ⊑ G) (hc8 : ¬ cycleGraph 8 ⊑ G)
    (c : (cycleGraph 6).Copy G) :
    ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w j) → j = i + 3) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w (i + 3)) → G.Adj (w j) (w (j + 3)) → j = i ∨ j = i + 3) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3) := by
  have hc_step : ∀ i : Fin 6, G.Adj (c i) (c (i + 1)) :=
    fun i => c.toHom.map_rel' (fin6_cycle_step i)
  have hc_prev : ∀ i : Fin 6, G.Adj (c i) (c (i + 5)) := by
    intro i
    have h := (hc_step (i + 5)).symm
    rwa [fin6_add_five_add_one i] at h
  -- c is induced by triangle-freeness and C4-freeness
  have hc_induced : ∀ i j : Fin 6, G.Adj (c i) (c j) → j = i + 1 ∨ j = i + 5 := by
    intro i j hadj
    rcases fin6_cases_diff i j with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hadj (G.loopless.irrefl _)
    · exact Or.inl rfl
    · exact absurd hadj.symm
        (htf (c i) (c (i + 1)) (c (i + 2)) (hc_step i)
          (by simpa [add_assoc] using hc_step (i + 1)))
    · exfalso
      apply hc4
      exact OMA.R_Erdos64_erdos_64_R4.square_of_four (hc_step i)
        (by simpa [add_assoc] using hc_step (i + 1))
        (by simpa [add_assoc] using hc_step (i + 2))
        hadj.symm
        (fun h => fin6_ne_add_two i (c.injective h))
        (fun h => fin6_ne_add_two (i + 1) (by simpa [add_assoc] using c.injective h))
    · exact absurd hadj
        (htf (c (i + 4)) (c (i + 5)) (c i)
          (by simpa [add_assoc] using hc_step (i + 4)) (hc_prev i).symm)
    · exact Or.inr rfl
  -- Unique third neighbor w_fn i of c i
  have hex_w : ∀ i : Fin 6,
      (((G.neighborFinset (c i)).erase (c (i + 1))).erase (c (i + 5))).Nonempty := by
    intro i
    have hne15 : c (i + 5) ≠ c (i + 1) := fun h => (fin6_step_ne i).symm (c.injective h)
    have hm1 : c (i + 1) ∈ G.neighborFinset (c i) := (G.mem_neighborFinset _ _).mpr (hc_step i)
    have hm5 : c (i + 5) ∈ (G.neighborFinset (c i)).erase (c (i + 1)) :=
      Finset.mem_erase.mpr ⟨hne15, (G.mem_neighborFinset _ _).mpr (hc_prev i)⟩
    have hcard : (((G.neighborFinset (c i)).erase (c (i + 1))).erase (c (i + 5))).card = 1 := by
      rw [Finset.card_erase_of_mem hm5, Finset.card_erase_of_mem hm1,
        card_neighborFinset_eq_degree, hdeg (c i)]
    exact Finset.card_pos.mp (by omega)
  let w_fn : Fin 6 → V := fun i => (hex_w i).choose
  have hw_spec : ∀ i : Fin 6, w_fn i ≠ c (i + 5) ∧ w_fn i ≠ c (i + 1) ∧ G.Adj (c i) (w_fn i) := by
    intro i
    have hm := (hex_w i).choose_spec
    obtain ⟨hne5, hm'⟩ := Finset.mem_erase.mp hm
    obtain ⟨hne1, hmn⟩ := Finset.mem_erase.mp hm'
    exact ⟨hne5, hne1, (G.mem_neighborFinset _ _).mp hmn⟩
  have hw_adj : ∀ i : Fin 6, G.Adj (c i) (w_fn i) := fun i => (hw_spec i).2.2
  have hcw_ne : ∀ i j : Fin 6, c i ≠ w_fn j := by
    intro i j heq
    obtain ⟨hne5, hne1, hadj⟩ := hw_spec j
    rcases hc_induced j i (heq ▸ hadj) with rfl | rfl
    · exact hne1 heq.symm
    · exact hne5 heq.symm
  -- Injectivity of w_fn using ¬C3, ¬C4, ¬C5
  have hw_inj : Injective w_fn := by
    intro i j hij
    have hadj_i : G.Adj (c i) (w_fn i) := hw_adj i
    have hadj_j : G.Adj (c j) (w_fn i) := hij ▸ hw_adj j
    rcases fin6_cases_diff i j with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact absurd hadj_i.symm (htf (c i) (c (i + 1)) (w_fn i) (hc_step i) hadj_j)
    · exfalso
      apply hc4
      exact OMA.R_Erdos64_erdos_64_R4.square_of_four (hc_step i)
        (by simpa [add_assoc] using hc_step (i + 1)) hadj_j hadj_i.symm
        (fun h => fin6_ne_add_two i (c.injective h))
        (hcw_ne (i + 1) i)
    · exfalso
      obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ := fin6_arc4_distinct i
      apply hc5
      -- 5-cycle: [c i, c (i + 1), c (i + 2), c (i + 3), w_fn i]
      exact copy_five G (c i) (c (i + 1)) (c (i + 2)) (c (i + 3)) (w_fn i)
        (hc_step i)
        (by simpa [add_assoc] using hc_step (i + 1))
        (by simpa [add_assoc] using hc_step (i + 2))
        hadj_j hadj_i.symm
        (nodup_five
          (fun h => hd1 (c.injective h))
          (fun h => hd2 (c.injective h))
          (fun h => hd3 (c.injective h))
          (hcw_ne i i)
          (fun h => hd4 (c.injective h))
          (fun h => hd5 (c.injective h))
          (hcw_ne (i + 1) i)
          (fun h => hd6 (c.injective h))
          (hcw_ne (i + 2) i)
          (hcw_ne (i + 3) i))
    · exfalso
      apply hc4
      have hstep4 : G.Adj (c (i + 4)) (c (i + 5)) := by simpa [add_assoc] using hc_step (i + 4)
      have hstep5 : G.Adj (c (i + 5)) (c i) := by
        simpa [fin6_add_five_add_one i] using hc_step (i + 5)
      exact OMA.R_Erdos64_erdos_64_R4.square_of_four hstep4 hstep5 hadj_i hadj_j.symm
        (fun h => fin6_ne_add_two (i + 4) (by simpa [fin6_add_four_add_two i] using c.injective h))
        (hcw_ne (i + 5) i)
    · exact absurd hadj_j.symm (htf (c (i + 5)) (c i) (w_fn i) (hc_prev i).symm hadj_i)
  let w : Fin 6 ↪ V := ⟨w_fn, hw_inj⟩
  -- Every internal spoke chord is antipodal: j = i + 3
  have hw_chord : ∀ i j : Fin 6, G.Adj (w i) (w j) → j = i + 3 := by
    intro i j hadj
    rcases fin6_cases_diff i j with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hadj (G.loopless.irrefl _)
    · exfalso
      apply hc4
      exact OMA.R_Erdos64_erdos_64_R4.square_of_four (hc_step i) (hw_adj (i + 1))
        hadj.symm (hw_adj i).symm (hcw_ne i (i + 1)) (hcw_ne (i + 1) i)
    · exfalso
      obtain ⟨hd1, hd2, _, hd4, _, _⟩ := fin6_arc4_distinct i
      apply hc5
      -- 5-cycle: [c i, c (i + 1), c (i + 2), w (i + 2), w i]
      exact copy_five G (c i) (c (i + 1)) (c (i + 2)) (w (i + 2)) (w i)
        (hc_step i)
        (by simpa [add_assoc] using hc_step (i + 1))
        (hw_adj (i + 2)) hadj.symm (hw_adj i).symm
        (nodup_five
          (fun h => hd1 (c.injective h))
          (fun h => hd2 (c.injective h))
          (hcw_ne i (i + 2))
          (hcw_ne i i)
          (fun h => hd4 (c.injective h))
          (hcw_ne (i + 1) (i + 2))
          (hcw_ne (i + 1) i)
          (hcw_ne (i + 2) (i + 2))
          (hcw_ne (i + 2) i)
          (fun h => hd2 (w.injective h.symm)))
    · rfl
    · exfalso
      obtain ⟨hr1, hr2, hr3⟩ := fin6_arc4_rev_distinct i
      apply hc5
      -- 5-cycle: [c (i + 4), c (i + 5), c i, w i, w (i + 4)]
      exact copy_five G (c (i + 4)) (c (i + 5)) (c i) (w i) (w (i + 4))
        (by simpa [add_assoc] using hc_step (i + 4))
        (hc_prev i).symm
        (hw_adj i) hadj (hw_adj (i + 4)).symm
        (nodup_five
          (fun h => hr1 (c.injective h))
          (fun h => hr2 (c.injective h))
          (hcw_ne (i + 4) i)
          (hcw_ne (i + 4) (i + 4))
          (fun h => hr3 (c.injective h))
          (hcw_ne (i + 5) i)
          (hcw_ne (i + 5) (i + 4))
          (hcw_ne i i)
          (hcw_ne i (i + 4))
          (fun h => fin6_ne_add_four i (w.injective h)))
    · exfalso
      apply hc4
      exact OMA.R_Erdos64_erdos_64_R4.square_of_four (hc_prev i) (hw_adj (i + 5))
        hadj.symm (hw_adj i).symm (hcw_ne i (i + 5)) (hcw_ne (i + 5) i)
  -- Helper: adjacent antipodal chords (k, k + 3) and (k + 1, k + 4) create an 8-cycle
  have hno_adj_antipodal : ∀ k : Fin 6,
      G.Adj (w k) (w (k + 3)) → G.Adj (w (k + 1)) (w (k + 4)) → False := by
    intro k hk1 hk2
    obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ := fin6_antipodal_distinct k
    have hc_ne : ∀ a b : Fin 6, a ≠ b → c a ≠ c b := fun a b h heq => h (c.injective heq)
    have hw_ne : ∀ a b : Fin 6, a ≠ b → w a ≠ w b := fun a b h heq => h (w.injective heq)
    apply hc8
    -- 8-cycle: [c k, w k, w (k + 3), c (k + 3), c (k + 4), w (k + 4), w (k + 1), c (k + 1)]
    exact copy_eight G (c k) (w k) (w (k + 3)) (c (k + 3)) (c (k + 4)) (w (k + 4))
      (w (k + 1)) (c (k + 1))
      (hw_adj k) hk1 (hw_adj (k + 3)).symm
      (by simpa [add_assoc] using hc_step (k + 3))
      (hw_adj (k + 4)) hk2.symm (hw_adj (k + 1)).symm (hc_step k).symm
      (nodup_eight
        (hcw_ne k k) (hcw_ne k (k + 3)) (hc_ne k (k + 3) hd1) (hc_ne k (k + 4) hd2)
        (hcw_ne k (k + 4)) (hcw_ne k (k + 1)) (hc_ne k (k + 1) hd3)
        (hw_ne k (k + 3) hd1) (hcw_ne (k + 3) k).symm (hcw_ne (k + 4) k).symm
        (hw_ne k (k + 4) hd2) (hw_ne k (k + 1) hd3) (hcw_ne (k + 1) k).symm
        (hcw_ne (k + 3) (k + 3)).symm (hcw_ne (k + 4) (k + 3)).symm
        (hw_ne (k + 3) (k + 4) hd4) (hw_ne (k + 3) (k + 1) hd5) (hcw_ne (k + 1) (k + 3)).symm
        (hc_ne (k + 3) (k + 4) hd4) (hcw_ne (k + 3) (k + 4)) (hcw_ne (k + 3) (k + 1))
        (hc_ne (k + 3) (k + 1) hd5)
        (hcw_ne (k + 4) (k + 4)) (hcw_ne (k + 4) (k + 1)) (hc_ne (k + 4) (k + 1) hd6)
        (hw_ne (k + 4) (k + 1) hd6) (hcw_ne (k + 1) (k + 4)).symm
        (hcw_ne (k + 1) (k + 1)).symm)
  -- Uniqueness of antipodal spoke chord
  have hw_antipodal_uniq : ∀ i j : Fin 6,
      G.Adj (w i) (w (i + 3)) → G.Adj (w j) (w (j + 3)) → j = i ∨ j = i + 3 := by
    intro i j hi hj
    rcases fin6_cases_diff i j with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exfalso
      rw [fin6_add_one_add_three i] at hj
      exact hno_adj_antipodal i hi hj
    · exfalso
      rw [fin6_add_two_add_three i] at hj
      have hj' : G.Adj (w (i + 5)) (w (i + 5 + 3)) := by
        rw [fin6_add_five_add_three i]
        exact hj.symm
      have hi' : G.Adj (w (i + 5 + 1)) (w (i + 5 + 4)) := by
        rw [fin6_add_five_add_one i, fin6_add_five_add_four i]
        exact hi
      exact hno_adj_antipodal (i + 5) hj' hi'
    · exact Or.inr rfl
    · exfalso
      rw [fin6_add_four_add_three i] at hj
      exact hno_adj_antipodal i hi hj.symm
    · exfalso
      have hi' : G.Adj (w (i + 5 + 1)) (w (i + 5 + 4)) := by
        rw [fin6_add_five_add_one i, fin6_add_five_add_four i]
        exact hi
      exact hno_adj_antipodal (i + 5) hj hi'
  -- Helper 1 for external vertices: u adjacent to w k and w (k + 1) creates a 5-cycle
  have hno_ext_add1 : ∀ (u : V) (hu_c : ∀ l, u ≠ c l) (hu_w : ∀ l, u ≠ w l) (k : Fin 6),
      G.Adj u (w k) → G.Adj u (w (k + 1)) → False := by
    intro u hu_c hu_w k huk huk1
    apply hc5
    -- 5-cycle: [u, w k, c k, c (k + 1), w (k + 1)]
    exact copy_five G u (w k) (c k) (c (k + 1)) (w (k + 1))
      huk (hw_adj k).symm (hc_step k) (hw_adj (k + 1)) huk1.symm
      (nodup_five
        (hu_w k) (hu_c k) (hu_c (k + 1)) (hu_w (k + 1))
        (hcw_ne k k).symm (hcw_ne (k + 1) k).symm (fun h => fin6_ne_add_one k (w.injective h))
        (fun h => fin6_ne_add_one k (c.injective h)) (hcw_ne k (k + 1))
        (hcw_ne (k + 1) (k + 1)))
  -- Helper 2 for external vertices: u adjacent to w k and w (k + 2) creates an 8-cycle
  have hno_ext_add2 : ∀ (u : V) (hu_c : ∀ l, u ≠ c l) (hu_w : ∀ l, u ≠ w l) (k : Fin 6),
      G.Adj u (w k) → G.Adj u (w (k + 2)) → False := by
    intro u hu_c hu_w k huk huk2
    obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10⟩ := fin6_arc5_distinct k
    have hc_ne : ∀ a b : Fin 6, a ≠ b → c a ≠ c b := fun a b h heq => h (c.injective heq)
    apply hc8
    -- 8-cycle: [u, w k, c k, c (k + 5), c (k + 4), c (k + 3), c (k + 2), w (k + 2)]
    exact copy_eight G u (w k) (c k) (c (k + 5)) (c (k + 4)) (c (k + 3)) (c (k + 2)) (w (k + 2))
      huk (hw_adj k).symm (hc_prev k)
      (by simpa [add_assoc] using (hc_step (k + 4)).symm)
      (by simpa [add_assoc] using (hc_step (k + 3)).symm)
      (by simpa [add_assoc] using (hc_step (k + 2)).symm)
      (hw_adj (k + 2)) huk2.symm
      (nodup_eight
        (hu_w k) (hu_c k) (hu_c (k + 5)) (hu_c (k + 4)) (hu_c (k + 3)) (hu_c (k + 2)) (hu_w (k + 2))
        (hcw_ne k k).symm (hcw_ne (k + 5) k).symm (hcw_ne (k + 4) k).symm
        (hcw_ne (k + 3) k).symm (hcw_ne (k + 2) k).symm (fun h => ha4 (w.injective h))
        (hc_ne k (k + 5) ha1) (hc_ne k (k + 4) ha2) (hc_ne k (k + 3) ha3) (hc_ne k (k + 2) ha4)
        (hcw_ne k (k + 2))
        (hc_ne (k + 5) (k + 4) ha5) (hc_ne (k + 5) (k + 3) ha6) (hc_ne (k + 5) (k + 2) ha7)
        (hcw_ne (k + 5) (k + 2))
        (hc_ne (k + 4) (k + 3) ha8) (hc_ne (k + 4) (k + 2) ha9) (hcw_ne (k + 4) (k + 2))
        (hc_ne (k + 3) (k + 2) ha10) (hcw_ne (k + 3) (k + 2))
        (hcw_ne (k + 2) (k + 2)))
  have hu_spoke_antipodal : ∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
      ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3 := by
    intro u hu_c hu_w i j hui huj
    rcases fin6_cases_diff i j with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exfalso; exact hno_ext_add1 u hu_c hu_w i hui huj
    · exfalso; exact hno_ext_add2 u hu_c hu_w i hui huj
    · exact Or.inr rfl
    · exfalso
      have hui' : G.Adj u (w (i + 4 + 2)) := by
        rw [fin6_add_four_add_two i]
        exact hui
      exact hno_ext_add2 u hu_c hu_w (i + 4) huj hui'
    · exfalso
      have hui' : G.Adj u (w (i + 5 + 1)) := by
        rw [fin6_add_five_add_one i]
        exact hui
      exact hno_ext_add1 u hu_c hu_w (i + 5) huj hui'
  exact ⟨w, hcw_ne, hw_adj, hw_chord, hw_antipodal_uniq, hu_spoke_antipodal⟩

/- ### Part 4: High-girth (girth ≥ 7) depth-3 Moore + twice-prime bound 24 ≤ |V| -/

private lemma girth7_order_ge_24 {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg : ∀ z, G.degree z = 3)
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ¬ cycleGraph 4 ⊑ G) (hc5 : ¬ cycleGraph 5 ⊑ G) (hc6 : ¬ cycleGraph 6 ⊑ G)
    (heven : Even (Fintype.card V))
    (h2p : ∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p) :
    24 ≤ Fintype.card V := by
  obtain ⟨x⟩ := hconn.nonempty
  have hcard_nx : (G.neighborFinset x).card = 3 := by
    rw [card_neighborFinset_eq_degree, hdeg x]
  obtain ⟨u0, u1, u2, hu01, hu02, hu12, hNx⟩ := Finset.card_eq_three.mp hcard_nx
  let u : Fin 3 → V := fun i => if i = 0 then u0 else if i = 1 then u1 else u2
  have hu_adj : ∀ i : Fin 3, G.Adj x (u i) := by
    intro i
    have hm : u i ∈ G.neighborFinset x := by
      rw [hNx]
      rcases fin3_cases i with rfl | rfl | rfl <;> simp [u]
    exact (G.mem_neighborFinset x (u i)).mp hm
  have hu_inj : Injective u := by
    intro i j hij
    rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    simp only [u, ↓reduceIte] at hij ⊢
    · exact absurd hij hu01
    · exact absurd hij hu02
    · exact absurd hij.symm hu01
    · exact absurd hij hu12
    · exact absurd hij.symm hu02
    · exact absurd hij.symm hu12
  let s : Fin 3 → Bool → V :=
    fun i => Classical.choose (two_other_neighbors_complete hdeg (hu_adj i))
  have hs_adj : ∀ i bit1, G.Adj (u i) (s i bit1) :=
    fun i => (Classical.choose_spec (two_other_neighbors_complete hdeg (hu_adj i))).1
  have hs_ne_x : ∀ i bit1, s i bit1 ≠ x :=
    fun i => (Classical.choose_spec (two_other_neighbors_complete hdeg (hu_adj i))).2.1
  have hs_sib_ne : ∀ i, s i false ≠ s i true :=
    fun i => (Classical.choose_spec (two_other_neighbors_complete hdeg (hu_adj i))).2.2.1
  let b : Fin 3 → Bool → Bool → V :=
    fun i bit1 => Classical.choose (two_other_neighbors_complete hdeg (hs_adj i bit1))
  have hb_adj : ∀ i bit1 bit2, G.Adj (s i bit1) (b i bit1 bit2) :=
    fun i bit1 => (Classical.choose_spec (two_other_neighbors_complete hdeg (hs_adj i bit1))).1
  have hb_ne_u : ∀ i bit1 bit2, b i bit1 bit2 ≠ u i :=
    fun i bit1 => (Classical.choose_spec (two_other_neighbors_complete hdeg (hs_adj i bit1))).2.1
  have hb_sib_ne : ∀ i bit1, b i bit1 false ≠ b i bit1 true :=
    fun i bit1 => (Classical.choose_spec (two_other_neighbors_complete hdeg (hs_adj i bit1))).2.2.1
  have hbool_ne : ∀ {f : Bool → V}, f false ≠ f true → ∀ bit bit', bit ≠ bit' → f bit ≠ f bit' := by
    intro f hft bit bit' hne
    cases bit <;> cases bit'
    · exact absurd rfl hne
    · exact hft
    · exact hft.symm
    · exact absurd rfl hne
  -- Cross-layer and intra-layer non-collision lemmas
  have hu_ne_x : ∀ i, u i ≠ x := fun i => (G.ne_of_adj (hu_adj i)).symm
  have hs_ne_all_u : ∀ i bit1 j, s i bit1 ≠ u j := by
    intro i bit1 j heq
    by_cases hij : i = j
    · subst hij
      exact G.loopless.irrefl (u i) (heq ▸ hs_adj i bit1)
    · exact htf x (u i) (u j) (hu_adj i) (heq ▸ hs_adj i bit1) (hu_adj j).symm
  have hs_inj : ∀ i bit1 j bit1', s i bit1 = s j bit1' → i = j ∧ bit1 = bit1' := by
    intro i bit1 j bit1' heq
    by_cases hij : i = j
    · subst hij
      refine ⟨rfl, ?_⟩
      by_contra hne
      exact hbool_ne (hs_sib_ne i) bit1 bit1' hne heq
    · exfalso
      apply hc4
      exact OMA.R_Erdos64_erdos_64_R4.square_of_four (hu_adj i) (hs_adj i bit1)
        (heq ▸ (hs_adj j bit1').symm) (hu_adj j).symm
        (hs_ne_x i bit1).symm (fun h => hij (hu_inj h))
  have hb_ne_x : ∀ i bit1 bit2, b i bit1 bit2 ≠ x := by
    intro i bit1 bit2 heq
    exact htf x (u i) (s i bit1) (hu_adj i) (hs_adj i bit1) (heq ▸ hb_adj i bit1 bit2)
  have hb_ne_all_u : ∀ i bit1 bit2 j, b i bit1 bit2 ≠ u j := by
    intro i bit1 bit2 j heq
    by_cases hij : i = j
    · subst hij
      exact hb_ne_u i bit1 bit2 heq
    · apply hc4
      exact OMA.R_Erdos64_erdos_64_R4.square_of_four (hu_adj i) (hs_adj i bit1)
        (heq ▸ hb_adj i bit1 bit2) (hu_adj j).symm
        (hs_ne_x i bit1).symm (fun h => hij (hu_inj h))
  have hb_ne_all_s : ∀ i bit1 bit2 j bit0, b i bit1 bit2 ≠ s j bit0 := by
    intro i bit1 bit2 j bit0 heq
    by_cases hij : i = j
    · subst hij
      by_cases hb0 : bit1 = bit0
      · subst hb0
        exact G.loopless.irrefl (s i bit1) (heq ▸ hb_adj i bit1 bit2)
      · exact htf (u i) (s i bit1) (s i bit0) (hs_adj i bit1)
          (heq ▸ hb_adj i bit1 bit2) (hs_adj i bit0).symm
    · apply hc5
      -- 5-cycle: [x, u i, s i bit1, s j bit0, u j]
      exact copy_five G x (u i) (s i bit1) (s j bit0) (u j)
        (hu_adj i) (hs_adj i bit1) (heq ▸ hb_adj i bit1 bit2)
        (hs_adj j bit0).symm (hu_adj j).symm
        (nodup_five
          (hu_ne_x i).symm (hs_ne_x i bit1).symm (hs_ne_x j bit0).symm (hu_ne_x j).symm
          (hs_ne_all_u i bit1 i).symm (hs_ne_all_u j bit0 i).symm (fun h => hij (hu_inj h))
          (fun h => hij (hs_inj i bit1 j bit0 h).1) (hs_ne_all_u i bit1 j)
          (hs_ne_all_u j bit0 j))
  have hb_inj : ∀ i bit1 bit2 j bit1' bit2',
      b i bit1 bit2 = b j bit1' bit2' → i = j ∧ bit1 = bit1' ∧ bit2 = bit2' := by
    intro i bit1 bit2 j bit1' bit2' heq
    by_cases hij : i = j
    · subst hij
      by_cases hb1 : bit1 = bit1'
      · subst hb1
        refine ⟨rfl, rfl, ?_⟩
        by_contra hb2
        exact hbool_ne (hb_sib_ne i bit1) bit2 bit2' hb2 heq
      · exfalso
        apply hc4
        exact OMA.R_Erdos64_erdos_64_R4.square_of_four (hs_adj i bit1) (hb_adj i bit1 bit2)
          (heq ▸ (hb_adj i bit1' bit2').symm) (hs_adj i bit1').symm
          (hb_ne_u i bit1 bit2).symm (hbool_ne (hs_sib_ne i) bit1 bit1' hb1)
    · exfalso
      apply hc6
      -- 6-cycle: [x, u i, s i bit1, b i bit1 bit2, s j bit1', u j]
      exact copy_six G x (u i) (s i bit1) (b i bit1 bit2) (s j bit1') (u j)
        (hu_adj i) (hs_adj i bit1) (hb_adj i bit1 bit2)
        (heq ▸ (hb_adj j bit1' bit2').symm) (hs_adj j bit1').symm (hu_adj j).symm
        (nodup_six
          (hu_ne_x i).symm (hs_ne_x i bit1).symm (hb_ne_x i bit1 bit2).symm
          (hs_ne_x j bit1').symm (hu_ne_x j).symm
          (hs_ne_all_u i bit1 i).symm (hb_ne_u i bit1 bit2).symm
          (hs_ne_all_u j bit1' i).symm (fun h => hij (hu_inj h))
          (hb_ne_all_s i bit1 bit2 i bit1).symm (fun h => hij (hs_inj i bit1 j bit1' h).1)
          (hs_ne_all_u i bit1 j)
          (hb_ne_all_s i bit1 bit2 j bit1') (hb_ne_all_u i bit1 bit2 j)
          (hs_ne_all_u j bit1' j))
  -- Combine all 22 vertices into an injection into V
  let tree22 : Unit ⊕ Fin 3 ⊕ (Fin 3 × Bool) ⊕ (Fin 3 × Bool × Bool) → V := fun t =>
    match t with
    | Sum.inl _ => x
    | Sum.inr (Sum.inl i) => u i
    | Sum.inr (Sum.inr (Sum.inl p)) => s p.1 p.2
    | Sum.inr (Sum.inr (Sum.inr q)) => b q.1 q.2.1 q.2.2
  have htree22_inj : Injective tree22 := by
    rintro (⟨⟩ | i | ⟨i, bit1⟩ | ⟨i, bit1, bit2⟩)
      (⟨⟩ | j | ⟨j, bit1'⟩ | ⟨j, bit1', bit2'⟩) heq
    · rfl
    · exact absurd heq.symm (hu_ne_x j)
    · exact absurd heq.symm (hs_ne_x j bit1')
    · exact absurd heq.symm (hb_ne_x j bit1' bit2')
    · exact absurd heq (hu_ne_x i)
    · exact congrArg (Sum.inr ∘ Sum.inl) (hu_inj heq)
    · exact absurd heq.symm (hs_ne_all_u j bit1' i)
    · exact absurd heq.symm (hb_ne_all_u j bit1' bit2' i)
    · exact absurd heq (hs_ne_x i bit1)
    · exact absurd heq (hs_ne_all_u i bit1 j)
    · obtain ⟨rfl, rfl⟩ := hs_inj i bit1 j bit1' heq
      rfl
    · exact absurd heq.symm (hb_ne_all_s j bit1' bit2' i bit1)
    · exact absurd heq (hb_ne_x i bit1 bit2)
    · exact absurd heq (hb_ne_all_u i bit1 bit2 j)
    · exact absurd heq (hb_ne_all_s i bit1 bit2 j bit1')
    · obtain ⟨rfl, rfl, rfl⟩ := hb_inj i bit1 bit2 j bit1' bit2' heq
      rfl
  have hge22 : 22 ≤ Fintype.card V := by
    have hle := Fintype.card_le_of_injective tree22 htree22_inj
    rwa [card_tree22] at hle
  have hne22 : Fintype.card V ≠ 22 := h2p 11 prime_11
  obtain ⟨m, hm⟩ := heven
  omega

end StructuralProofs

theorem main : H1 → H2 → H3 → OMA.R_Erdos64_erdos_64_R4_H2_R1.H2 := by
  intro h1 h2 h3 V G _ _ hconn hnobr hdeg hvt hnbip htf hc4 hc8 heven hge18 hpow h2p hinv
  have hpair : ∀ a b : V, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1 :=
    common_neighbor_le_one hc4
  have hext8 : ∀ x : V, 8 ≤ (univ.filter (fun y : V =>
      y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y))).card := by
    intro x
    have hb := exterior_card_ge hdeg x
    omega
  by_cases hc5 : cycleGraph 5 ⊑ G
  · have hvt5 : ∀ v : V, ∃ c : (cycleGraph 5).Copy G, c 0 = v :=
      vt_every_vertex_on_cycle hvt hc5
    have hpcol : ∀ c : (cycleGraph 5).Copy G, ∃ w : Fin 5 ↪ V,
        (∀ i j, c i ≠ w j) ∧
        (∀ i, G.Adj (c i) (w i)) ∧
        (∀ i, ¬ G.Adj (w i) (w (i + 1))) ∧
        (∀ i j : Fin 5, G.Adj (w i) (w (i + 2)) → G.Adj (w j) (w (j + 2)) → i = j) ∧
        (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
          (univ.filter (fun i : Fin 5 => G.Adj u (w i))).card ≤ 2) :=
      fun c => pentagon_collar hdeg htf hpair hc8 c
    exact h1 V G hconn hnobr hdeg hvt hnbip htf hpair hc4 hc5 hc8 hext8 hvt5 hpcol
      heven hge18 hpow h2p hinv
  · by_cases hc6 : cycleGraph 6 ⊑ G
    · have hvt6 : ∀ v : V, ∃ c : (cycleGraph 6).Copy G, c 0 = v :=
        vt_every_vertex_on_cycle hvt hc6
      have hhcol : ∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
          (∀ i j, c i ≠ w j) ∧
          (∀ i, G.Adj (c i) (w i)) ∧
          (∀ i j : Fin 6, G.Adj (w i) (w j) → j = i + 3) ∧
          (∀ i j : Fin 6, G.Adj (w i) (w (i + 3)) → G.Adj (w j) (w (j + 3)) → j = i ∨ j = i + 3) ∧
          (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
            ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3) :=
        fun c => girth6_hexagon_collar hdeg htf hc4 hc5 hc8 c
      exact h2 V G hconn hnobr hdeg hvt hnbip htf hpair hc4 hc5 hc6 hc8 hext8 hvt6 hhcol
        heven hge18 hpow h2p hinv
    · have hge24 : 24 ≤ Fintype.card V :=
        girth7_order_ge_24 hconn hdeg htf hc4 hc5 hc6 heven h2p
      have hext14 : ∀ x : V, 14 ≤ (univ.filter (fun y : V =>
          y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y))).card := by
        intro x
        have hb := exterior_card_ge hdeg x
        omega
      exact h3 V G hconn hnobr hdeg hvt hnbip htf hpair hc4 hc5 hc6 hc8 hext14
        heven hge24 hpow h2p hinv

end OMA.R_Erdos64_erdos_64_R4_H2_R1_H2_R1
