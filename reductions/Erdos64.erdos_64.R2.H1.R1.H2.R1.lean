import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1
import Mathlib

/-!
# Girth-stratified collar and Moore reduction of mixed-degree critical girth-≥-5 graphs (Erdős #64)

Step `H2` of `Erdos64.erdos_64.R2.H1.R1` concerns connected mixed-degree graphs `G` on `Fin n`
(`n ≥ 14`, `3 ≤ G.minDegree`, `∃ v, 4 ≤ G.degree v`) of girth at least `5` with no `8`-cycle,
where high-degree vertices (`deg ≥ 4`) form an independent set, every vertex has a cubic neighbor,
and `8 * n ≤ 11 * |V_3|` (with `22 ≤ n` when `8 * n = 11 * |V_3|`).

This reduction proves five unconditional extremal theorems in Lean 4 and splits the mixed-degree
branch into three sharp girth regimes (`H1`: girth `5`, `H2`: girth `6`, `H3`: girth `≥ 7`):

1. **Degree and high-degree density bounds**: for every vertex `x`, combining `3 ≤ G.minDegree`
   with `2 + ∑_{u ∈ N(x)} deg(u) ≤ n` yields `3 * G.degree x + 2 ≤ n`, and partitioning `Fin n`
   into `V_3` and `V_{≥ 4}` transforms `8 * n ≤ 11 * |V_3|` into `11 * |V_{≥ 4}| ≤ 3 * n`.
2. **Mixed-degree universal pentagon-collar and cubic-edge theorem (`pentagon_cubic_edge`,
   `pentagon_collar_min3`)**: around every `5`-cycle `c` in `G`, independence of `V_{≥ 4}` forces
   an adjacent cubic edge `G.degree (c i) = 3 ∧ G.degree (c (i + 1)) = 3`, and `3 ≤ G.minDegree`
   yields an injective `5`-spoke collar `w : Fin 5 ↪ Fin n` disjoint from `c` with no consecutive
   spoke edges, at most one diagonal spoke chord, and external spoke degree at most `2`.
3. **Mixed-degree universal girth-`6` hexagon-collar theorem (`girth6_hexagon_collar_min3`)**: when
   `¬ cycleGraph 5 ⊑ G` and `cycleGraph 6 ⊑ G`, every `6`-cycle `c` admits an injective `6`-spoke
   collar `w : Fin 6 ↪ Fin n` disjoint from `c` whose internal spoke chords are strictly antipodal
   (`j = i + 3`, at most one) and whose external vertices hit only antipodal spoke pairs.
4. **Elimination of `n = 14, 15, 16, 17` for `girth ≥ 6` (`girth6_mixed_order_ge_18`)**: when
   `¬ cycleGraph 5 ⊑ G`, expanding `4` branches from `v_0` (`4 ≤ G.degree v_0`) produces an
   `8`-vertex independent second sphere `S_2` sending at least `16` edges to the exterior `R`
   (`n = 13 + |R|`), with at most `4` neighbors per `y ∈ R`, giving `17 ≤ n`; at `n = 17`
   (`|R| = 4`), equality forces two distinct `y_1, y_2 ∈ R` to hit all `4` branches while sharing
   at most `1` common neighbor, disagreeing on `≥ 2` branches and tracing an explicit `8`-cycle,
   hence `18 ≤ n`.
5. **High-girth (`girth ≥ 7`) mixed-degree Moore bound `29 ≤ n` (`girth7_mixed_order_ge_29`)**:
   when `¬ cycleGraph 5 ⊑ G` and `¬ cycleGraph 6 ⊑ G`, expanding non-backtracking walks of length
   `≤ 3` along `4` branches from `v_0` (`4 ≤ G.degree v_0`) injects
   `Unit ⊕ Fin 4 ⊕ (Fin 4 × Bool) ⊕ (Fin 4 × Bool × Bool)` (`1 + 4 + 8 + 16 = 29` vertices) into
   `Fin n`, eliminating all `15` orders `14 ≤ n ≤ 28` in one step.
-/

namespace OMA.R_Erdos64_erdos_64_R2_H1_R1_H2_R1

open SimpleGraph Finset Function

section DecidableHelpers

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

private lemma fin5_no_alt_bool :
    ¬ ∃ p : Fin 5 → Bool,
      ∀ i : Fin 5, (p i = true ∨ p (i + 1) = true) ∧ ¬ (p i = true ∧ p (i + 1) = true) := by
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

private lemma card_tree29 :
    Fintype.card (Unit ⊕ Fin 4 ⊕ (Fin 4 × Bool) ⊕ (Fin 4 × Bool × Bool)) = 29 := by
  decide

end DecidableHelpers

open scoped Classical

/-- Pentagon branch (`girth = 5`): connected mixed-degree graphs of order `n ≥ 14` containing a
`5`-cycle, with degree bound `3 * deg(x) + 2 ≤ n`, high-degree count bound `11 * |V_{≥4}| ≤ 3 * n`,
an adjacent cubic edge on every `5`-cycle, and the universal `5`-spoke collar invariant. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    3 ≤ G.minDegree →
    (∃ v, 4 ≤ G.degree v) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    cycleGraph 5 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    (∀ x : Fin n, 2 + ∑ u ∈ G.neighborFinset x, G.degree u ≤ n) →
    (∀ x : Fin n, 3 * G.degree x + 2 ≤ n) →
    (∀ C : Finset (Fin n), C.Nonempty → (∃ x, x ∉ C) →
      (∀ ⦃a b⦄, a ∈ C → G.Adj a b → G.degree b = 3 → b ∈ C) →
      ∃ v ∉ C, 4 ≤ G.degree v ∧ G.degree v - 2 ≤ ((G.neighborFinset v) ∩ C).card) →
    (∀ C : (G.induce {x : Fin n | G.degree x = 3}).ConnectedComponent, 4 ≤ C.supp.ncard) →
    8 * n ≤ 11 * (univ.filter (fun x => G.degree x = 3)).card →
    11 * (univ.filter (fun x => 4 ≤ G.degree x)).card ≤ 3 * n →
    (8 * n = 11 * (univ.filter (fun x => G.degree x = 3)).card → 22 ≤ n) →
    (∀ c : (cycleGraph 5).Copy G,
      (∃ i : Fin 5, G.degree (c i) = 3 ∧ G.degree (c (i + 1)) = 3) ∧
      ∃ w : Fin 5 ↪ Fin n,
        (∀ i j, c i ≠ w j) ∧
        (∀ i, G.Adj (c i) (w i)) ∧
        (∀ i, ¬ G.Adj (w i) (w (i + 1))) ∧
        (∀ i j : Fin 5, G.Adj (w i) (w (i + 2)) → G.Adj (w j) (w (j + 2)) → i = j) ∧
        (∀ u : Fin n, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
          (univ.filter (fun i : Fin 5 => G.Adj u (w i))).card ≤ 2)) →
    14 ≤ n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- Hexagon branch (`girth = 6`): connected mixed-degree graphs of order `n ≥ 18` avoiding
`C3, C4, C5, C8` and containing a `6`-cycle, with `3 * deg(x) + 2 ≤ n`, `11 * |V_{≥4}| ≤ 3 * n`,
and the universal `6`-spoke collar invariant. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    3 ≤ G.minDegree →
    (∃ v, 4 ≤ G.degree v) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 5 ⊑ G →
    cycleGraph 6 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    (∀ x : Fin n, 2 + ∑ u ∈ G.neighborFinset x, G.degree u ≤ n) →
    (∀ x : Fin n, 3 * G.degree x + 2 ≤ n) →
    (∀ C : Finset (Fin n), C.Nonempty → (∃ x, x ∉ C) →
      (∀ ⦃a b⦄, a ∈ C → G.Adj a b → G.degree b = 3 → b ∈ C) →
      ∃ v ∉ C, 4 ≤ G.degree v ∧ G.degree v - 2 ≤ ((G.neighborFinset v) ∩ C).card) →
    (∀ C : (G.induce {x : Fin n | G.degree x = 3}).ConnectedComponent, 4 ≤ C.supp.ncard) →
    8 * n ≤ 11 * (univ.filter (fun x => G.degree x = 3)).card →
    11 * (univ.filter (fun x => 4 ≤ G.degree x)).card ≤ 3 * n →
    (8 * n = 11 * (univ.filter (fun x => G.degree x = 3)).card → 22 ≤ n) →
    (∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ Fin n,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w j) → j = i + 3) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w (i + 3)) → G.Adj (w j) (w (j + 3)) → j = i ∨ j = i + 3) ∧
      (∀ u : Fin n, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3)) →
    18 ≤ n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- High-girth branch (`girth ≥ 7`): connected mixed-degree graphs of order `n ≥ 29` avoiding
`C3, C4, C5, C6, C8`, with `3 * deg(x) + 2 ≤ n` and `11 * |V_{≥4}| ≤ 3 * n`. -/
def H3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    3 ≤ G.minDegree →
    (∃ v, 4 ≤ G.degree v) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 5 ⊑ G →
    ¬ cycleGraph 6 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    (∀ x : Fin n, 2 + ∑ u ∈ G.neighborFinset x, G.degree u ≤ n) →
    (∀ x : Fin n, 3 * G.degree x + 2 ≤ n) →
    (∀ C : Finset (Fin n), C.Nonempty → (∃ x, x ∉ C) →
      (∀ ⦃a b⦄, a ∈ C → G.Adj a b → G.degree b = 3 → b ∈ C) →
      ∃ v ∉ C, 4 ≤ G.degree v ∧ G.degree v - 2 ≤ ((G.neighborFinset v) ∩ C).card) →
    (∀ C : (G.induce {x : Fin n | G.degree x = 3}).ConnectedComponent, 4 ≤ C.supp.ncard) →
    8 * n ≤ 11 * (univ.filter (fun x => G.degree x = 3)).card →
    11 * (univ.filter (fun x => 4 ≤ G.degree x)).card ≤ 3 * n →
    29 ≤ n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

section StructuralProofs

/- ### Cycle embedding and girth primitives -/

private lemma nodup_four {X : Type*} {v0 v1 v2 v3 : X}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3)
    (h23 : v2 ≠ v3) :
    ([v0, v1, v2, v3] : List X).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  exact ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23⟩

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

private lemma copy_of_periodic {X : Type*} (K : SimpleGraph X) (N : ℕ) (_hN : 3 ≤ N) (d : ℕ → X)
    (hper : ∀ m, d (m + N) = d m) (hadj : ∀ m, K.Adj (d m) (d (m + 1)))
    (hinj : ∀ a b, a < N → b < N → d a = d b → a = b) : cycleGraph N ⊑ K := by
  have step : ∀ t t' : Fin N, (t' - t).val = 1 → K.Adj (d t.val) (d t'.val) := by
    intro t t' h
    rw [Fin.val_sub] at h
    have ht := t.isLt
    have ht' := t'.isLt
    by_cases hs : N - t.val + t'.val < N
    · rw [Nat.mod_eq_of_lt hs] at h
      have h0 : t'.val = 0 := by omega
      have h1 : t.val + 1 = N := by omega
      have e : d t'.val = d (t.val + 1) := by rw [h0, h1, ← hper 0, Nat.zero_add]
      rw [e]
      exact hadj _
    · have hs2 : N - t.val + t'.val - N < N := by omega
      rw [Nat.mod_eq_sub_mod (show N - t.val + t'.val ≥ N by omega), Nat.mod_eq_of_lt hs2] at h
      have h1 : t'.val = t.val + 1 := by omega
      rw [h1]
      exact hadj _
  refine ⟨⟨⟨fun t => d t.val, ?_⟩, ?_⟩⟩
  · intro t t' h
    rw [cycleGraph_adj'] at h
    rcases h with h | h
    · exact (step t' t h).symm
    · exact step t t' h
  · intro t t' h
    change d t.val = d t'.val at h
    exact Fin.ext (hinj _ _ t.isLt t'.isLt h)

private lemma square_of_four {X : Type*} {K : SimpleGraph X} {v0 v1 v2 v3 : X}
    (h01 : K.Adj v0 v1) (h12 : K.Adj v1 v2) (h23 : K.Adj v2 v3) (h30 : K.Adj v3 v0)
    (h02 : v0 ≠ v2) (h13 : v1 ≠ v3) :
    cycleGraph 4 ⊑ K := by
  have hnodup : ([v0, v1, v2, v3] : List X).Nodup :=
    nodup_four (K.ne_of_adj h01) h02 (K.ne_of_adj h30).symm
      (K.ne_of_adj h12) h13 (K.ne_of_adj h23)
  let v : Fin 4 → X := ![v0, v1, v2, v3]
  have hget : ∀ i : Fin 4, ([v0, v1, v2, v3] : List X)[i.val]'(by simp) = v i := by
    intro i; fin_cases i <;> rfl
  have hinj : Injective v := by
    intro i j hij
    have h' : ([v0, v1, v2, v3] : List X)[i.val]'(by simp) =
        ([v0, v1, v2, v3] : List X)[j.val]'(by simp) := by
      rw [hget i, hget j]; exact hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp h')
  apply copy_of_periodic K 4 (by decide) (fun m => v ⟨m % 4, Nat.mod_lt _ (by omega)⟩)
  · intro m; simp [Nat.add_mod_right]
  · intro m
    have hr : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    have hnext : (m + 1) % 4 = (m % 4 + 1) % 4 := by omega
    rcases hr with hr | hr | hr | hr <;>
      simp [v, hnext, hr, h01, h12, h23, h30]
  · intro a b ha hb hab
    have := hinj hab
    simp [Fin.ext_iff, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact this

private lemma copy_five {X : Type*} (K : SimpleGraph X)
    (v0 v1 v2 v3 v4 : X)
    (h01 : K.Adj v0 v1) (h12 : K.Adj v1 v2) (h23 : K.Adj v2 v3)
    (h34 : K.Adj v3 v4) (h40 : K.Adj v4 v0)
    (hnodup : ([v0, v1, v2, v3, v4] : List X).Nodup) :
    cycleGraph 5 ⊑ K := by
  let v : Fin 5 → X := ![v0, v1, v2, v3, v4]
  have hget : ∀ i : Fin 5, ([v0, v1, v2, v3, v4] : List X)[i.val]'(by simp) = v i := by
    intro i; fin_cases i <;> rfl
  have hinj : Injective v := by
    intro i j hij
    have h' : ([v0, v1, v2, v3, v4] : List X)[i.val]'(by simp) =
        ([v0, v1, v2, v3, v4] : List X)[j.val]'(by simp) := by
      rw [hget i, hget j]; exact hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp h')
  apply copy_of_periodic K 5 (by decide) (fun m => v ⟨m % 5, Nat.mod_lt _ (by omega)⟩)
  · intro m; simp [Nat.add_mod_right]
  · intro m
    have hr : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
    have hnext : (m + 1) % 5 = (m % 5 + 1) % 5 := by omega
    rcases hr with hr | hr | hr | hr | hr <;>
      simp [v, hnext, hr, h01, h12, h23, h34, h40]
  · intro a b ha hb hab
    have := hinj hab
    simp [Fin.ext_iff, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact this

private lemma copy_six {X : Type*} (K : SimpleGraph X)
    (v0 v1 v2 v3 v4 v5 : X)
    (h01 : K.Adj v0 v1) (h12 : K.Adj v1 v2) (h23 : K.Adj v2 v3)
    (h34 : K.Adj v3 v4) (h45 : K.Adj v4 v5) (h50 : K.Adj v5 v0)
    (hnodup : ([v0, v1, v2, v3, v4, v5] : List X).Nodup) :
    cycleGraph 6 ⊑ K := by
  let v : Fin 6 → X := ![v0, v1, v2, v3, v4, v5]
  have hget : ∀ i : Fin 6, ([v0, v1, v2, v3, v4, v5] : List X)[i.val]'(by simp) = v i := by
    intro i; fin_cases i <;> rfl
  have hinj : Injective v := by
    intro i j hij
    have h' : ([v0, v1, v2, v3, v4, v5] : List X)[i.val]'(by simp) =
        ([v0, v1, v2, v3, v4, v5] : List X)[j.val]'(by simp) := by
      rw [hget i, hget j]; exact hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp h')
  apply copy_of_periodic K 6 (by decide) (fun m => v ⟨m % 6, Nat.mod_lt _ (by omega)⟩)
  · intro m; simp [Nat.add_mod_right]
  · intro m
    have hr : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
    have hnext : (m + 1) % 6 = (m % 6 + 1) % 6 := by omega
    rcases hr with hr | hr | hr | hr | hr | hr <;>
      simp [v, hnext, hr, h01, h12, h23, h34, h45, h50]
  · intro a b ha hb hab
    have := hinj hab
    simp [Fin.ext_iff, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact this

private lemma copy_eight {X : Type*} (K : SimpleGraph X)
    (v0 v1 v2 v3 v4 v5 v6 v7 : X)
    (h01 : K.Adj v0 v1) (h12 : K.Adj v1 v2) (h23 : K.Adj v2 v3) (h34 : K.Adj v3 v4)
    (h45 : K.Adj v4 v5) (h56 : K.Adj v5 v6) (h67 : K.Adj v6 v7) (h70 : K.Adj v7 v0)
    (hnodup : ([v0, v1, v2, v3, v4, v5, v6, v7] : List X).Nodup) :
    cycleGraph 8 ⊑ K := by
  let v : Fin 8 → X := ![v0, v1, v2, v3, v4, v5, v6, v7]
  have hget : ∀ i : Fin 8, ([v0, v1, v2, v3, v4, v5, v6, v7] : List X)[i.val]'(by simp) = v i := by
    intro i; fin_cases i <;> rfl
  have hinj : Injective v := by
    intro i j hij
    have h' : ([v0, v1, v2, v3, v4, v5, v6, v7] : List X)[i.val]'(by simp) =
        ([v0, v1, v2, v3, v4, v5, v6, v7] : List X)[j.val]'(by simp) := by
      rw [hget i, hget j]; exact hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp h')
  apply copy_of_periodic K 8 (by decide) (fun m => v ⟨m % 8, Nat.mod_lt _ (by omega)⟩)
  · intro m; simp [Nat.add_mod_right]
  · intro m
    have hr : m % 8 = 0 ∨ m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨
        m % 8 = 4 ∨ m % 8 = 5 ∨ m % 8 = 6 ∨ m % 8 = 7 := by omega
    have hnext : (m + 1) % 8 = (m % 8 + 1) % 8 := by omega
    rcases hr with hr | hr | hr | hr | hr | hr | hr | hr <;>
      simp [v, hnext, hr, h01, h12, h23, h34, h45, h56, h67, h70]
  · intro a b ha hb hab
    have := hinj hab
    simp [Fin.ext_iff, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact this

private lemma common_unique {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (pair : ∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1)
    {a b x y : Fin n} (hab : a ≠ b)
    (hax : G.Adj a x) (hbx : G.Adj b x) (hay : G.Adj a y) (hby : G.Adj b y) : x = y := by
  have hx : x ∈ (G.neighborFinset a) ∩ G.neighborFinset b :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a x).mpr hax, (G.mem_neighborFinset b x).mpr hbx⟩
  have hy : y ∈ (G.neighborFinset a) ∩ G.neighborFinset b :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a y).mpr hay, (G.mem_neighborFinset b y).mpr hby⟩
  exact Finset.card_le_one.mp (pair a b hab) x hx y hy

private lemma not_copy_four {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (pair : ∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) :
    ¬ cycleGraph 4 ⊑ G := by
  rintro ⟨c⟩
  have h02 : c 0 ≠ c 2 := fun h => by have := c.injective h; revert this; decide
  have h13 : c 1 ≠ c 3 := fun h => by have := c.injective h; revert this; decide
  have a01 : G.Adj (c 0) (c 1) := c.toHom.map_adj (by decide)
  have a21 : G.Adj (c 2) (c 1) := c.toHom.map_adj (by decide)
  have a03 : G.Adj (c 0) (c 3) := c.toHom.map_adj (by decide)
  have a23 : G.Adj (c 2) (c 3) := c.toHom.map_adj (by decide)
  exact h13 (common_unique pair h02 a01 a21 a03 a23)

/- ### Part 1: Degree and high-degree density bounds -/

private lemma degree_bound_and_high_density {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hmin : 3 ≤ G.minDegree)
    (hsum : ∀ x : Fin n, 2 + ∑ u ∈ G.neighborFinset x, G.degree u ≤ n)
    (hdvd8 : 8 * n ≤ 11 * (univ.filter (fun x => G.degree x = 3)).card) :
    (∀ x : Fin n, 3 * G.degree x + 2 ≤ n) ∧
    11 * (univ.filter (fun x => 4 ≤ G.degree x)).card ≤ 3 * n := by
  refine ⟨?_, ?_⟩
  · intro x
    have hlow : 3 * G.degree x ≤ ∑ u ∈ G.neighborFinset x, G.degree u := by
      calc 3 * G.degree x = ∑ _u ∈ G.neighborFinset x, 3 := by
            rw [Finset.sum_const, G.card_neighborFinset_eq_degree, smul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ G.neighborFinset x, G.degree u :=
            Finset.sum_le_sum (fun u _ => hmin.trans (G.minDegree_le_degree u))
    have hx := hsum x
    omega
  · let V3 : Finset (Fin n) := univ.filter (fun x => G.degree x = 3)
    let V4 : Finset (Fin n) := univ.filter (fun x => 4 ≤ G.degree x)
    have hdisj : Disjoint V3 V4 := by
      refine Finset.disjoint_left.mpr (fun x hx3 hx4 => ?_)
      have h1 : G.degree x = 3 := (Finset.mem_filter.mp hx3).2
      have h2 : 4 ≤ G.degree x := (Finset.mem_filter.mp hx4).2
      omega
    have hunion : V3 ∪ V4 = univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, V3, V4]
      have hge3 : 3 ≤ G.degree x := hmin.trans (G.minDegree_le_degree x)
      omega
    have hcard : n = V3.card + V4.card := by
      calc n = (univ : Finset (Fin n)).card := by simp
        _ = (V3 ∪ V4).card := by rw [← hunion]
        _ = V3.card + V4.card := Finset.card_union_of_disjoint hdisj
    change 11 * V4.card ≤ 3 * n
    change 8 * n ≤ 11 * V3.card at hdvd8
    omega

/- ### Part 2: Mixed-degree universal pentagon-collar and adjacent cubic edge -/

private lemma pentagon_cubic_edge {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hedge : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (c : (cycleGraph 5).Copy G) :
    ∃ i : Fin 5, G.degree (c i) = 3 ∧ G.degree (c (i + 1)) = 3 := by
  by_contra hno
  push Not at hno
  apply fin5_no_alt_bool
  refine ⟨fun i => decide (G.degree (c i) = 3), fun i => ?_⟩
  have hstep : G.Adj (c i) (c (i + 1)) := c.toHom.map_adj (fin5_c_adj i).1
  constructor
  · rcases hedge hstep with h3 | h3
    · exact Or.inl (decide_eq_true h3)
    · exact Or.inr (decide_eq_true h3)
  · rintro ⟨h1, h2⟩
    exact hno i (of_decide_eq_true h1) (of_decide_eq_true h2)

private lemma pentagon_collar_min3 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (tri : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (pair : ∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1)
    (no8 : ¬ cycleGraph 8 ⊑ G)
    (c : (cycleGraph 5).Copy G) :
    ∃ w : Fin 5 ↪ Fin n,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i, ¬ G.Adj (w i) (w (i + 1))) ∧
      (∀ i j : Fin 5, G.Adj (w i) (w (i + 2)) → G.Adj (w j) (w (j + 2)) → i = j) ∧
      (∀ u : Fin n, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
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
    have hge3 : 3 ≤ G.degree (c i) := hmin.trans (G.minDegree_le_degree (c i))
    have hcard : 1 ≤ (((G.neighborFinset (c i)).erase (c (i + 1))).erase (c (i + 4))).card := by
      rw [Finset.card_erase_of_mem hm4, Finset.card_erase_of_mem hm1,
        G.card_neighborFinset_eq_degree]
      omega
    exact Finset.card_pos.mp (by omega)
  let wFun : Fin 5 → Fin n := fun i => (hex_w i).choose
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
  let w : Fin 5 ↪ Fin n := ⟨wFun, hw_inj⟩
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
  have hu_le_two : ∀ u : Fin n, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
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

/- ### Part 3: Mixed-degree universal girth-6 hexagon-collar theorem -/

private lemma girth6_hexagon_collar_min3 {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hmin : 3 ≤ G.minDegree)
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ¬ cycleGraph 4 ⊑ G) (hc5 : ¬ cycleGraph 5 ⊑ G) (hc8 : ¬ cycleGraph 8 ⊑ G)
    (c : (cycleGraph 6).Copy G) :
    ∃ w : Fin 6 ↪ Fin n,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w j) → j = i + 3) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w (i + 3)) → G.Adj (w j) (w (j + 3)) → j = i ∨ j = i + 3) ∧
      (∀ u : Fin n, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3) := by
  have hc_step : ∀ i : Fin 6, G.Adj (c i) (c (i + 1)) :=
    fun i => c.toHom.map_rel' (fin6_cycle_step i)
  have hc_prev : ∀ i : Fin 6, G.Adj (c i) (c (i + 5)) := by
    intro i
    have h := (hc_step (i + 5)).symm
    rwa [fin6_add_five_add_one i] at h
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
      exact square_of_four (hc_step i)
        (by simpa [add_assoc] using hc_step (i + 1))
        (by simpa [add_assoc] using hc_step (i + 2))
        hadj.symm
        (fun h => fin6_ne_add_two i (c.injective h))
        (fun h => fin6_ne_add_two (i + 1) (by simpa [add_assoc] using c.injective h))
    · exact absurd hadj
        (htf (c (i + 4)) (c (i + 5)) (c i)
          (by simpa [add_assoc] using hc_step (i + 4)) (hc_prev i).symm)
    · exact Or.inr rfl
  have hex_w : ∀ i : Fin 6,
      (((G.neighborFinset (c i)).erase (c (i + 1))).erase (c (i + 5))).Nonempty := by
    intro i
    have hne15 : c (i + 5) ≠ c (i + 1) := fun h => (fin6_step_ne i).symm (c.injective h)
    have hm1 : c (i + 1) ∈ G.neighborFinset (c i) := (G.mem_neighborFinset _ _).mpr (hc_step i)
    have hm5 : c (i + 5) ∈ (G.neighborFinset (c i)).erase (c (i + 1)) :=
      Finset.mem_erase.mpr ⟨hne15, (G.mem_neighborFinset _ _).mpr (hc_prev i)⟩
    have hge3 : 3 ≤ G.degree (c i) := hmin.trans (G.minDegree_le_degree (c i))
    have hcard : 1 ≤ (((G.neighborFinset (c i)).erase (c (i + 1))).erase (c (i + 5))).card := by
      rw [Finset.card_erase_of_mem hm5, Finset.card_erase_of_mem hm1,
        G.card_neighborFinset_eq_degree]
      omega
    exact Finset.card_pos.mp (by omega)
  let w_fn : Fin 6 → Fin n := fun i => (hex_w i).choose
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
  have hw_inj : Injective w_fn := by
    intro i j hij
    have hadj_i : G.Adj (c i) (w_fn i) := hw_adj i
    have hadj_j : G.Adj (c j) (w_fn i) := hij ▸ hw_adj j
    rcases fin6_cases_diff i j with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact absurd hadj_i.symm (htf (c i) (c (i + 1)) (w_fn i) (hc_step i) hadj_j)
    · exfalso
      apply hc4
      exact square_of_four (hc_step i)
        (by simpa [add_assoc] using hc_step (i + 1)) hadj_j hadj_i.symm
        (fun h => fin6_ne_add_two i (c.injective h))
        (hcw_ne (i + 1) i)
    · exfalso
      obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ := fin6_arc4_distinct i
      apply hc5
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
      exact square_of_four hstep4 hstep5 hadj_i hadj_j.symm
        (fun h => fin6_ne_add_two (i + 4) (by simpa [fin6_add_four_add_two i] using c.injective h))
        (hcw_ne (i + 5) i)
    · exact absurd hadj_j.symm (htf (c (i + 5)) (c i) (w_fn i) (hc_prev i).symm hadj_i)
  let w : Fin 6 ↪ Fin n := ⟨w_fn, hw_inj⟩
  have hw_chord : ∀ i j : Fin 6, G.Adj (w i) (w j) → j = i + 3 := by
    intro i j hadj
    rcases fin6_cases_diff i j with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hadj (G.loopless.irrefl _)
    · exfalso
      apply hc4
      exact square_of_four (hc_step i) (hw_adj (i + 1))
        hadj.symm (hw_adj i).symm (hcw_ne i (i + 1)) (hcw_ne (i + 1) i)
    · exfalso
      obtain ⟨hd1, hd2, _, hd4, _, _⟩ := fin6_arc4_distinct i
      apply hc5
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
      exact square_of_four (hc_prev i) (hw_adj (i + 5))
        hadj.symm (hw_adj i).symm (hcw_ne i (i + 5)) (hcw_ne (i + 5) i)
  have hno_adj_antipodal : ∀ k : Fin 6,
      G.Adj (w k) (w (k + 3)) → G.Adj (w (k + 1)) (w (k + 4)) → False := by
    intro k hk1 hk2
    obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ := fin6_antipodal_distinct k
    have hc_ne : ∀ a b : Fin 6, a ≠ b → c a ≠ c b := fun a b h heq => h (c.injective heq)
    have hw_ne : ∀ a b : Fin 6, a ≠ b → w a ≠ w b := fun a b h heq => h (w.injective heq)
    apply hc8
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
  have hno_ext_add1 : ∀ (u : Fin n) (hu_c : ∀ l, u ≠ c l) (hu_w : ∀ l, u ≠ w l) (k : Fin 6),
      G.Adj u (w k) → G.Adj u (w (k + 1)) → False := by
    intro u hu_c hu_w k huk huk1
    apply hc5
    exact copy_five G u (w k) (c k) (c (k + 1)) (w (k + 1))
      huk (hw_adj k).symm (hc_step k) (hw_adj (k + 1)) huk1.symm
      (nodup_five
        (hu_w k) (hu_c k) (hu_c (k + 1)) (hu_w (k + 1))
        (hcw_ne k k).symm (hcw_ne (k + 1) k).symm (fun h => fin6_ne_add_one k (w.injective h))
        (fun h => fin6_ne_add_one k (c.injective h)) (hcw_ne k (k + 1))
        (hcw_ne (k + 1) (k + 1)))
  have hno_ext_add2 : ∀ (u : Fin n) (hu_c : ∀ l, u ≠ c l) (hu_w : ∀ l, u ≠ w l) (k : Fin 6),
      G.Adj u (w k) → G.Adj u (w (k + 2)) → False := by
    intro u hu_c hu_w k huk huk2
    obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10⟩ := fin6_arc5_distinct k
    have hc_ne : ∀ a b : Fin 6, a ≠ b → c a ≠ c b := fun a b h heq => h (c.injective heq)
    apply hc8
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
  have hu_spoke_antipodal : ∀ u : Fin n, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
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

/- ### Part 4: Girth-≥-6 mixed-degree bound 18 ≤ n and girth-≥-7 Moore bound 29 ≤ n -/

private lemma two_other_neighbors_min3 {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree) {p v : Fin n} (hpv : G.Adj p v) :
    ∃ f : Bool → Fin n, (∀ bit, G.Adj v (f bit)) ∧ (∀ bit, f bit ≠ p) ∧ f false ≠ f true := by
  have hge3 : 3 ≤ G.degree v := hmin.trans (G.minDegree_le_degree v)
  have hge2 : 2 ≤ ((G.neighborFinset v).erase p).card := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset v p).mpr hpv.symm),
      G.card_neighborFinset_eq_degree]
    omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hge2
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS_card
  have ha : a ≠ p ∧ a ∈ G.neighborFinset v := Finset.mem_erase.mp (hS_sub (by simp))
  have hb : b ≠ p ∧ b ∈ G.neighborFinset v := Finset.mem_erase.mp (hS_sub (by simp))
  refine ⟨fun bit => if bit then b else a, ?_, ?_, hab⟩
  · intro bit
    cases bit
    · exact (G.mem_neighborFinset v a).mp ha.2
    · exact (G.mem_neighborFinset v b).mp hb.2
  · intro bit
    cases bit
    · exact ha.1
    · exact hb.1

private lemma girth6_mixed_order_ge_18 {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (v0 : Fin n) (hv0 : 4 ≤ G.degree v0)
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (pair : ∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1)
    (hc5 : ¬ cycleGraph 5 ⊑ G) (hc8 : ¬ cycleGraph 8 ⊑ G) :
    18 ≤ n := by
  have hc4 : ¬ cycleGraph 4 ⊑ G := not_copy_four pair
  have hge4 : 4 ≤ (G.neighborFinset v0).card := by
    rwa [G.card_neighborFinset_eq_degree]
  obtain ⟨U0, hU0_sub, hU0_card⟩ := Finset.exists_subset_card_eq hge4
  let eU : Fin 4 ≃ ↥U0 := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hU0_card)).symm
  let u : Fin 4 → Fin n := fun i => (eU i).val
  have hu_inj : Injective u := fun _ _ h => eU.injective (Subtype.ext h)
  have hu_adj : ∀ i : Fin 4, G.Adj v0 (u i) :=
    fun i => (G.mem_neighborFinset _ _).mp (hU0_sub (eU i).property)
  have hu_ne_v0 : ∀ i : Fin 4, u i ≠ v0 := fun i => (G.ne_of_adj (hu_adj i)).symm
  let s : Fin 4 → Bool → Fin n :=
    fun i => Classical.choose (two_other_neighbors_min3 hmin (hu_adj i))
  have hs_adj : ∀ i bit1, G.Adj (u i) (s i bit1) :=
    fun i => (Classical.choose_spec (two_other_neighbors_min3 hmin (hu_adj i))).1
  have hs_ne_v0 : ∀ i bit1, s i bit1 ≠ v0 :=
    fun i => (Classical.choose_spec (two_other_neighbors_min3 hmin (hu_adj i))).2.1
  have hs_sib_ne : ∀ i, s i false ≠ s i true :=
    fun i => (Classical.choose_spec (two_other_neighbors_min3 hmin (hu_adj i))).2.2
  have hbool_ne : ∀ {f : Bool → Fin n},
      f false ≠ f true → ∀ bit bit', bit ≠ bit' → f bit ≠ f bit' := by
    intro f hft bit bit' hne
    cases bit <;> cases bit'
    · exact absurd rfl hne
    · exact hft
    · exact hft.symm
    · exact absurd rfl hne
  have hs_ne_all_u : ∀ i bit1 j, s i bit1 ≠ u j := by
    intro i bit1 j heq
    by_cases hij : i = j
    · subst hij
      exact G.loopless.irrefl (u i) (heq ▸ hs_adj i bit1)
    · exact htf v0 (u i) (u j) (hu_adj i) (heq ▸ hs_adj i bit1) (hu_adj j).symm
  have hs_inj : ∀ i bit1 j bit1', s i bit1 = s j bit1' → i = j ∧ bit1 = bit1' := by
    intro i bit1 j bit1' heq
    by_cases hij : i = j
    · subst hij
      refine ⟨rfl, ?_⟩
      by_contra hne
      exact hbool_ne (hs_sib_ne i) bit1 bit1' hne heq
    · exfalso
      apply hc4
      exact square_of_four (hu_adj i) (hs_adj i bit1)
        (heq ▸ (hs_adj j bit1').symm) (hu_adj j).symm
        (hs_ne_v0 i bit1).symm (fun h => hij (hu_inj h))
  -- S2 is independent and avoids B1 = {v0} ∪ range u except for parent u i
  have hs_nadj_v0 : ∀ i bit1, ¬ G.Adj (s i bit1) v0 :=
    fun i bit1 hadj => htf v0 (u i) (s i bit1) (hu_adj i) (hs_adj i bit1) hadj
  have hs_nadj_other_u : ∀ i bit1 j, j ≠ i → ¬ G.Adj (s i bit1) (u j) := by
    intro i bit1 j hji hadj
    apply hc4
    exact square_of_four (hu_adj i) (hs_adj i bit1) hadj (hu_adj j).symm
      (hs_ne_v0 i bit1).symm (fun h => hji.symm (hu_inj h))
  have hs_indep : ∀ i bit1 j bit1', ¬ G.Adj (s i bit1) (s j bit1') := by
    intro i bit1 j bit1' hadj
    by_cases hij : i = j
    · subst hij
      by_cases hb1 : bit1 = bit1'
      · subst hb1
        exact G.loopless.irrefl _ hadj
      · exact htf (u i) (s i bit1) (s i bit1') (hs_adj i bit1) hadj (hs_adj i bit1').symm
    · apply hc5
      exact copy_five G v0 (u i) (s i bit1) (s j bit1') (u j)
        (hu_adj i) (hs_adj i bit1) hadj (hs_adj j bit1').symm (hu_adj j).symm
        (nodup_five
          (hu_ne_v0 i).symm (hs_ne_v0 i bit1).symm (hs_ne_v0 j bit1').symm (hu_ne_v0 j).symm
          (hs_ne_all_u i bit1 i).symm (hs_ne_all_u j bit1' i).symm (fun h => hij (hu_inj h))
          (fun h => hij (hs_inj i bit1 j bit1' h).1) (hs_ne_all_u i bit1 j)
          (hs_ne_all_u j bit1' j))
  let B1 : Finset (Fin n) := insert v0 (univ.image u)
  let sPair : Fin 4 × Bool → Fin n := fun p => s p.1 p.2
  have hsPair_inj : Injective sPair := by
    rintro ⟨i, b1⟩ ⟨j, b2⟩ h
    obtain ⟨rfl, rfl⟩ := hs_inj i b1 j b2 h
    rfl
  let S2 : Finset (Fin n) := univ.image sPair
  let R : Finset (Fin n) := univ \ (B1 ∪ S2)
  have hB1_card : B1.card = 5 := by
    have hv0_not : v0 ∉ univ.image u := by
      intro hm
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
      exact hu_ne_v0 i hi
    rw [Finset.card_insert_of_notMem hv0_not, Finset.card_image_of_injective _ hu_inj,
      Finset.card_univ, Fintype.card_fin]
  have hS2_card : S2.card = 8 := by
    rw [Finset.card_image_of_injective _ hsPair_inj, Finset.card_univ]
    decide
  have hB1_S2_disj : Disjoint B1 S2 := by
    refine Finset.disjoint_left.mpr (fun z hzB hzS => ?_)
    obtain ⟨⟨i, bit1⟩, _, rfl⟩ := Finset.mem_image.mp hzS
    rcases Finset.mem_insert.mp hzB with heq | hzU
    · exact hs_ne_v0 i bit1 heq
    · obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hzU
      exact hs_ne_all_u i bit1 j heq.symm
  have hn_split : n = 13 + R.card := by
    have hs_u : (B1 ∪ S2) ∪ R = univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hd_u : Disjoint (B1 ∪ S2) R := disjoint_sdiff_self_right
    calc n = (univ : Finset (Fin n)).card := by simp
      _ = ((B1 ∪ S2) ∪ R).card := by rw [← hs_u]
      _ = (B1 ∪ S2).card + R.card := Finset.card_union_of_disjoint hd_u
      _ = B1.card + S2.card + R.card := by rw [Finset.card_union_of_disjoint hB1_S2_disj]
      _ = 13 + R.card := by rw [hB1_card, hS2_card]
  -- Every s i bit1 sends ≥ 2 edges into R
  have hs_degR_ge2 : ∀ p : Fin 4 × Bool, 2 ≤ (R.filter (fun y => G.Adj (sPair p) y)).card := by
    rintro ⟨i, bit1⟩
    have hsub : (G.neighborFinset (s i bit1)).erase (u i) ⊆
        R.filter (fun y => G.Adj (s i bit1) y) := by
      intro z hz
      obtain ⟨hz_ne_ui, hzN⟩ := Finset.mem_erase.mp hz
      have hadj : G.Adj (s i bit1) z := (G.mem_neighborFinset _ _).mp hzN
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, hadj⟩
      rw [Finset.mem_union]
      rintro (hzB1 | hzS2)
      · rcases Finset.mem_insert.mp hzB1 with rfl | hzU
        · exact hs_nadj_v0 i bit1 hadj
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hzU
          exact hs_nadj_other_u i bit1 j (fun h => hz_ne_ui (congrArg u h)) hadj
      · obtain ⟨⟨j, bit1'⟩, _, rfl⟩ := Finset.mem_image.mp hzS2
        exact hs_indep i bit1 j bit1' hadj
    have hge3 : 3 ≤ G.degree (s i bit1) := hmin.trans (G.minDegree_le_degree (s i bit1))
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr (hs_adj i bit1).symm),
      G.card_neighborFinset_eq_degree] at hle
    change 2 ≤ (R.filter (fun y => G.Adj (s i bit1) y)).card
    omega
  -- Per-branch degree of y ∈ R into {s i false, s i true} is at most 1
  let brDeg : Fin n → Fin 4 → ℕ := fun y i =>
    (if G.Adj y (s i false) then 1 else 0) + (if G.Adj y (s i true) then 1 else 0)
  have hbr_le1 : ∀ y ∈ R, ∀ i : Fin 4, brDeg y i ≤ 1 := by
    intro y hyR i
    have hy_ne_ui : y ≠ u i := by
      intro heq
      exact (Finset.mem_sdiff.mp hyR).2
        (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq.symm⟩)))
    by_cases h0 : G.Adj y (s i false)
    · by_cases h1 : G.Adj y (s i true)
      · exfalso
        exact hs_sib_ne i (common_unique pair hy_ne_ui h0 (hs_adj i false) h1 (hs_adj i true))
      · simp [brDeg, h0, h1]
    · by_cases h1 : G.Adj y (s i true) <;> simp [brDeg, h0, h1]
  have hsum_y_le4 : ∀ y ∈ R, ∑ i : Fin 4, brDeg y i ≤ 4 := by
    intro y hyR
    calc ∑ i : Fin 4, brDeg y i ≤ ∑ _i : Fin 4, 1 := Finset.sum_le_sum (fun i _ => hbr_le1 y hyR i)
      _ = 4 := by simp
  have hdouble : ∑ p : Fin 4 × Bool, (R.filter (fun y => G.Adj (sPair p) y)).card =
      ∑ y ∈ R, ∑ i : Fin 4, brDeg y i := by
    calc ∑ p : Fin 4 × Bool, (R.filter (fun y => G.Adj (sPair p) y)).card
        = ∑ p : Fin 4 × Bool, ∑ y ∈ R, (if G.Adj (sPair p) y then 1 else 0) :=
          Finset.sum_congr rfl (fun _ _ => Finset.card_filter _ _)
      _ = ∑ y ∈ R, ∑ p : Fin 4 × Bool, (if G.Adj (sPair p) y then 1 else 0) := Finset.sum_comm
      _ = ∑ y ∈ R, ∑ p : Fin 4 × Bool, (if G.Adj y (sPair p) then 1 else 0) :=
          Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun p _ => by
            simp only [G.adj_comm]))
      _ = ∑ y ∈ R, ∑ i : Fin 4, brDeg y i := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Fintype.sum_bool]
          simp [sPair, brDeg, add_comm]
  have hlow16 : 16 ≤ ∑ y ∈ R, ∑ i : Fin 4, brDeg y i := by
    rw [← hdouble]
    calc 16 = ∑ _p : Fin 4 × Bool, 2 := by decide
      _ ≤ ∑ p : Fin 4 × Bool, (R.filter (fun y => G.Adj (sPair p) y)).card :=
        Finset.sum_le_sum (fun p _ => hs_degR_ge2 p)
  have hupp4R : ∑ y ∈ R, ∑ i : Fin 4, brDeg y i ≤ 4 * R.card := by
    calc ∑ y ∈ R, ∑ i : Fin 4, brDeg y i ≤ ∑ _y ∈ R, 4 :=
          Finset.sum_le_sum (fun y hy => hsum_y_le4 y hy)
      _ = 4 * R.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hR_ge4 : 4 ≤ R.card := by omega
  -- Eliminate R.card = 4 (n = 17) by tracing an 8-cycle across two disagreeing branches
  have hR_ne4 : R.card ≠ 4 := by
    intro hR4
    have hall4 : ∀ y ∈ R, ∑ i : Fin 4, brDeg y i = 4 := by
      intro y hy
      by_contra hne
      have hlt : ∑ i : Fin 4, brDeg y i < 4 := lt_of_le_of_ne (hsum_y_le4 y hy) hne
      have hstrict : ∑ z ∈ R, ∑ i : Fin 4, brDeg z i < ∑ _z ∈ R, 4 :=
        Finset.sum_lt_sum (fun z hz => hsum_y_le4 z hz) ⟨y, hy, hlt⟩
      rw [Finset.sum_const, smul_eq_mul, hR4] at hstrict
      omega
    have hall_br1 : ∀ y ∈ R, ∀ i : Fin 4, ∃ bit : Bool, G.Adj y (s i bit) := by
      intro y hy i
      by_contra hno
      push Not at hno
      have hzero : brDeg y i = 0 := by simp [brDeg, hno false, hno true]
      have hlt : ∑ j : Fin 4, brDeg y j < ∑ _j : Fin 4, 1 :=
        Finset.sum_lt_sum (fun j _ => hbr_le1 y hy j) ⟨i, Finset.mem_univ i, by omega⟩
      have heq4 := hall4 y hy
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hlt
      omega
    obtain ⟨y1, hy1R, y2, hy2R, hy12⟩ := Finset.one_lt_card.mp (show 1 < R.card by omega)
    let f1 : Fin 4 → Bool := fun i => Classical.choose (hall_br1 y1 hy1R i)
    let f2 : Fin 4 → Bool := fun i => Classical.choose (hall_br1 y2 hy2R i)
    have hf1 : ∀ i : Fin 4, G.Adj y1 (s i (f1 i)) :=
      fun i => Classical.choose_spec (hall_br1 y1 hy1R i)
    have hf2 : ∀ i : Fin 4, G.Adj y2 (s i (f2 i)) :=
      fun i => Classical.choose_spec (hall_br1 y2 hy2R i)
    -- f1 and f2 agree on at most 1 branch (by common_unique on y1 ≠ y2)
    have hagree_at_most_one : ∀ i j : Fin 4, i ≠ j → f1 i = f2 i → f1 j ≠ f2 j := by
      intro i j hij hi hj
      have hc1 : G.Adj y2 (s i (f1 i)) := hi ▸ hf2 i
      have hc2 : G.Adj y2 (s j (f1 j)) := hj ▸ hf2 j
      have heq_s := common_unique pair hy12 (hf1 i) hc1 (hf1 j) hc2
      exact hij (hs_inj i (f1 i) j (f1 j) heq_s).1
    have hex_pair : ∃ i j : Fin 4, i ≠ j ∧ f1 i ≠ f2 i ∧ f1 j ≠ f2 j := by
      by_cases h0 : f1 0 = f2 0
      · exact ⟨1, 2, by decide, hagree_at_most_one 0 1 (by decide) h0,
          hagree_at_most_one 0 2 (by decide) h0⟩
      · by_cases h1 : f1 1 = f2 1
        · exact ⟨0, 2, by decide, h0, hagree_at_most_one 1 2 (by decide) h1⟩
        · exact ⟨0, 1, by decide, h0, h1⟩
    obtain ⟨i, j, hij, hfi, hfj⟩ := hex_pair
    -- Helper: y ∈ R is distinct from B1 and S2
    have hy_ne_u : ∀ y ∈ R, ∀ k : Fin 4, y ≠ u k := fun y hy k h =>
      (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_left _
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, h.symm⟩)))
    have hy_ne_s : ∀ y ∈ R, ∀ k bit, y ≠ s k bit := fun y hy k bit h =>
      (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(k, bit), Finset.mem_univ _, h.symm⟩))
    apply hc8
    -- 8-cycle: [u i, s i (f1 i), y1, s j (f1 j), u j, s j (f2 j), y2, s i (f2 i)]
    exact copy_eight G (u i) (s i (f1 i)) y1 (s j (f1 j)) (u j) (s j (f2 j)) y2 (s i (f2 i))
      (hs_adj i (f1 i)) (hf1 i).symm (hf1 j) (hs_adj j (f1 j)).symm
      (hs_adj j (f2 j)) (hf2 j).symm (hf2 i) (hs_adj i (f2 i)).symm
      (nodup_eight
        (hs_ne_all_u i (f1 i) i).symm (hy_ne_u y1 hy1R i).symm
        (hs_ne_all_u j (f1 j) i).symm (fun h => hij (hu_inj h))
        (hs_ne_all_u j (f2 j) i).symm (hy_ne_u y2 hy2R i).symm
        (hs_ne_all_u i (f2 i) i).symm
        (hy_ne_s y1 hy1R i (f1 i)).symm (fun h => hij (hs_inj i (f1 i) j (f1 j) h).1)
        (hs_ne_all_u i (f1 i) j) (fun h => hij (hs_inj i (f1 i) j (f2 j) h).1)
        (hy_ne_s y2 hy2R i (f1 i)).symm (hbool_ne (hs_sib_ne i) (f1 i) (f2 i) hfi)
        (hy_ne_s y1 hy1R j (f1 j)) (hy_ne_u y1 hy1R j) (hy_ne_s y1 hy1R j (f2 j))
        hy12 (hy_ne_s y1 hy1R i (f2 i))
        (hs_ne_all_u j (f1 j) j) (hbool_ne (hs_sib_ne j) (f1 j) (f2 j) hfj)
        (hy_ne_s y2 hy2R j (f1 j)).symm (fun h => hij.symm (hs_inj j (f1 j) i (f2 i) h).1)
        (hs_ne_all_u j (f2 j) j).symm (hy_ne_u y2 hy2R j).symm (hs_ne_all_u i (f2 i) j).symm
        (hy_ne_s y2 hy2R j (f2 j)).symm (fun h => hij.symm (hs_inj j (f2 j) i (f2 i) h).1)
        (hy_ne_s y2 hy2R i (f2 i)))
  omega

private lemma girth7_mixed_order_ge_29 {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (v0 : Fin n) (hv0 : 4 ≤ G.degree v0)
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (pair : ∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1)
    (hc5 : ¬ cycleGraph 5 ⊑ G) (hc6 : ¬ cycleGraph 6 ⊑ G) :
    29 ≤ n := by
  have hc4 : ¬ cycleGraph 4 ⊑ G := not_copy_four pair
  have hge4 : 4 ≤ (G.neighborFinset v0).card := by
    rwa [G.card_neighborFinset_eq_degree]
  obtain ⟨U0, hU0_sub, hU0_card⟩ := Finset.exists_subset_card_eq hge4
  let eU : Fin 4 ≃ ↥U0 := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hU0_card)).symm
  let u : Fin 4 → Fin n := fun i => (eU i).val
  have hu_inj : Injective u := fun _ _ h => eU.injective (Subtype.ext h)
  have hu_adj : ∀ i : Fin 4, G.Adj v0 (u i) :=
    fun i => (G.mem_neighborFinset _ _).mp (hU0_sub (eU i).property)
  have hu_ne_v0 : ∀ i : Fin 4, u i ≠ v0 := fun i => (G.ne_of_adj (hu_adj i)).symm
  let s : Fin 4 → Bool → Fin n :=
    fun i => Classical.choose (two_other_neighbors_min3 hmin (hu_adj i))
  have hs_adj : ∀ i bit1, G.Adj (u i) (s i bit1) :=
    fun i => (Classical.choose_spec (two_other_neighbors_min3 hmin (hu_adj i))).1
  have hs_ne_v0 : ∀ i bit1, s i bit1 ≠ v0 :=
    fun i => (Classical.choose_spec (two_other_neighbors_min3 hmin (hu_adj i))).2.1
  have hs_sib_ne : ∀ i, s i false ≠ s i true :=
    fun i => (Classical.choose_spec (two_other_neighbors_min3 hmin (hu_adj i))).2.2
  let b : Fin 4 → Bool → Bool → Fin n :=
    fun i bit1 => Classical.choose (two_other_neighbors_min3 hmin (hs_adj i bit1))
  have hb_adj : ∀ i bit1 bit2, G.Adj (s i bit1) (b i bit1 bit2) :=
    fun i bit1 => (Classical.choose_spec (two_other_neighbors_min3 hmin (hs_adj i bit1))).1
  have hb_ne_u : ∀ i bit1 bit2, b i bit1 bit2 ≠ u i :=
    fun i bit1 => (Classical.choose_spec (two_other_neighbors_min3 hmin (hs_adj i bit1))).2.1
  have hb_sib_ne : ∀ i bit1, b i bit1 false ≠ b i bit1 true :=
    fun i bit1 => (Classical.choose_spec (two_other_neighbors_min3 hmin (hs_adj i bit1))).2.2
  have hbool_ne : ∀ {f : Bool → Fin n},
      f false ≠ f true → ∀ bit bit', bit ≠ bit' → f bit ≠ f bit' := by
    intro f hft bit bit' hne
    cases bit <;> cases bit'
    · exact absurd rfl hne
    · exact hft
    · exact hft.symm
    · exact absurd rfl hne
  have hs_ne_all_u : ∀ i bit1 j, s i bit1 ≠ u j := by
    intro i bit1 j heq
    by_cases hij : i = j
    · subst hij
      exact G.loopless.irrefl (u i) (heq ▸ hs_adj i bit1)
    · exact htf v0 (u i) (u j) (hu_adj i) (heq ▸ hs_adj i bit1) (hu_adj j).symm
  have hs_inj : ∀ i bit1 j bit1', s i bit1 = s j bit1' → i = j ∧ bit1 = bit1' := by
    intro i bit1 j bit1' heq
    by_cases hij : i = j
    · subst hij
      refine ⟨rfl, ?_⟩
      by_contra hne
      exact hbool_ne (hs_sib_ne i) bit1 bit1' hne heq
    · exfalso
      apply hc4
      exact square_of_four (hu_adj i) (hs_adj i bit1)
        (heq ▸ (hs_adj j bit1').symm) (hu_adj j).symm
        (hs_ne_v0 i bit1).symm (fun h => hij (hu_inj h))
  have hb_ne_v0 : ∀ i bit1 bit2, b i bit1 bit2 ≠ v0 := by
    intro i bit1 bit2 heq
    exact htf v0 (u i) (s i bit1) (hu_adj i) (hs_adj i bit1) (heq ▸ hb_adj i bit1 bit2)
  have hb_ne_all_u : ∀ i bit1 bit2 j, b i bit1 bit2 ≠ u j := by
    intro i bit1 bit2 j heq
    by_cases hij : i = j
    · subst hij
      exact hb_ne_u i bit1 bit2 heq
    · apply hc4
      exact square_of_four (hu_adj i) (hs_adj i bit1)
        (heq ▸ hb_adj i bit1 bit2) (hu_adj j).symm
        (hs_ne_v0 i bit1).symm (fun h => hij (hu_inj h))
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
      exact copy_five G v0 (u i) (s i bit1) (s j bit0) (u j)
        (hu_adj i) (hs_adj i bit1) (heq ▸ hb_adj i bit1 bit2)
        (hs_adj j bit0).symm (hu_adj j).symm
        (nodup_five
          (hu_ne_v0 i).symm (hs_ne_v0 i bit1).symm (hs_ne_v0 j bit0).symm (hu_ne_v0 j).symm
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
        exact square_of_four (hs_adj i bit1) (hb_adj i bit1 bit2)
          (heq ▸ (hb_adj i bit1' bit2').symm) (hs_adj i bit1').symm
          (hb_ne_u i bit1 bit2).symm (hbool_ne (hs_sib_ne i) bit1 bit1' hb1)
    · exfalso
      apply hc6
      exact copy_six G v0 (u i) (s i bit1) (b i bit1 bit2) (s j bit1') (u j)
        (hu_adj i) (hs_adj i bit1) (hb_adj i bit1 bit2)
        (heq ▸ (hb_adj j bit1' bit2').symm) (hs_adj j bit1').symm (hu_adj j).symm
        (nodup_six
          (hu_ne_v0 i).symm (hs_ne_v0 i bit1).symm (hb_ne_v0 i bit1 bit2).symm
          (hs_ne_v0 j bit1').symm (hu_ne_v0 j).symm
          (hs_ne_all_u i bit1 i).symm (hb_ne_u i bit1 bit2).symm
          (hs_ne_all_u j bit1' i).symm (fun h => hij (hu_inj h))
          (hb_ne_all_s i bit1 bit2 i bit1).symm (fun h => hij (hs_inj i bit1 j bit1' h).1)
          (hs_ne_all_u i bit1 j)
          (hb_ne_all_s i bit1 bit2 j bit1') (hb_ne_all_u i bit1 bit2 j)
          (hs_ne_all_u j bit1' j))
  let tree29 : Unit ⊕ Fin 4 ⊕ (Fin 4 × Bool) ⊕ (Fin 4 × Bool × Bool) → Fin n := fun t =>
    match t with
    | Sum.inl _ => v0
    | Sum.inr (Sum.inl i) => u i
    | Sum.inr (Sum.inr (Sum.inl p)) => s p.1 p.2
    | Sum.inr (Sum.inr (Sum.inr q)) => b q.1 q.2.1 q.2.2
  have htree29_inj : Injective tree29 := by
    rintro (⟨⟩ | i | ⟨i, bit1⟩ | ⟨i, bit1, bit2⟩)
      (⟨⟩ | j | ⟨j, bit1'⟩ | ⟨j, bit1', bit2'⟩) heq
    · rfl
    · exact absurd heq.symm (hu_ne_v0 j)
    · exact absurd heq.symm (hs_ne_v0 j bit1')
    · exact absurd heq.symm (hb_ne_v0 j bit1' bit2')
    · exact absurd heq (hu_ne_v0 i)
    · exact congrArg (Sum.inr ∘ Sum.inl) (hu_inj heq)
    · exact absurd heq.symm (hs_ne_all_u j bit1' i)
    · exact absurd heq.symm (hb_ne_all_u j bit1' bit2' i)
    · exact absurd heq (hs_ne_v0 i bit1)
    · exact absurd heq (hs_ne_all_u i bit1 j)
    · obtain ⟨rfl, rfl⟩ := hs_inj i bit1 j bit1' heq
      rfl
    · exact absurd heq.symm (hb_ne_all_s j bit1' bit2' i bit1)
    · exact absurd heq (hb_ne_v0 i bit1 bit2)
    · exact absurd heq (hb_ne_all_u i bit1 bit2 j)
    · exact absurd heq (hb_ne_all_s i bit1 bit2 j bit1')
    · obtain ⟨rfl, rfl, rfl⟩ := hb_inj i bit1 bit2 j bit1' bit2' heq
      rfl
  have hle := Fintype.card_le_of_injective tree29 htree29_inj
  rwa [card_tree29, Fintype.card_fin] at hle

end StructuralProofs

theorem main : H1 → H2 → H3 → OMA.R_Erdos64_erdos_64_R2_H1_R1.H2 := by
  intro h1 h2 h3 n G _ hconn hmin hex4 hedge hnbr htri hpair hc8 hecc hsum hcut hcomp hdvd8 h22 h14
  obtain ⟨hdeg_ub, hhigh11⟩ := degree_bound_and_high_density hmin hsum hdvd8
  have hc4 : ¬ cycleGraph 4 ⊑ G := not_copy_four hpair
  by_cases hc5 : cycleGraph 5 ⊑ G
  · have hp_inv : ∀ c : (cycleGraph 5).Copy G,
        (∃ i : Fin 5, G.degree (c i) = 3 ∧ G.degree (c (i + 1)) = 3) ∧
        ∃ w : Fin 5 ↪ Fin n,
          (∀ i j, c i ≠ w j) ∧
          (∀ i, G.Adj (c i) (w i)) ∧
          (∀ i, ¬ G.Adj (w i) (w (i + 1))) ∧
          (∀ i j : Fin 5, G.Adj (w i) (w (i + 2)) → G.Adj (w j) (w (j + 2)) → i = j) ∧
          (∀ u : Fin n, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
            (univ.filter (fun i : Fin 5 => G.Adj u (w i))).card ≤ 2) :=
      fun c => ⟨pentagon_cubic_edge hedge c, pentagon_collar_min3 G hmin htri hpair hc8 c⟩
    exact h1 n G hconn hmin hex4 hedge hnbr htri hpair hc5 hc8 hecc hsum hdeg_ub hcut hcomp
      hdvd8 hhigh11 h22 hp_inv h14
  · obtain ⟨v0, hv0⟩ := id hex4
    by_cases hc6 : cycleGraph 6 ⊑ G
    · have h18 : 18 ≤ n := girth6_mixed_order_ge_18 hmin v0 hv0 htri hpair hc5 hc8
      have hhcol : ∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ Fin n,
          (∀ i j, c i ≠ w j) ∧
          (∀ i, G.Adj (c i) (w i)) ∧
          (∀ i j : Fin 6, G.Adj (w i) (w j) → j = i + 3) ∧
          (∀ i j : Fin 6, G.Adj (w i) (w (i + 3)) → G.Adj (w j) (w (j + 3)) → j = i ∨ j = i + 3) ∧
          (∀ u : Fin n, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
            ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3) :=
        fun c => girth6_hexagon_collar_min3 G hmin htri hc4 hc5 hc8 c
      exact h2 n G hconn hmin hex4 hedge hnbr htri hpair hc5 hc6 hc8 hecc hsum hdeg_ub hcut hcomp
        hdvd8 hhigh11 h22 hhcol h18
    · have h29 : 29 ≤ n := girth7_mixed_order_ge_29 hmin v0 hv0 htri hpair hc5 hc6
      exact h3 n G hconn hmin hex4 hedge hnbr htri hpair hc5 hc6 hc8 hecc hsum hdeg_ub hcut hcomp
        hdvd8 hhigh11 h29

end OMA.R_Erdos64_erdos_64_R2_H1_R1_H2_R1
