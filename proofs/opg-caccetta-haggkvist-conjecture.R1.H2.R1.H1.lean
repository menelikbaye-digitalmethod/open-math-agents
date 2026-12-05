import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1
import Mathlib

/-!
# Caccetta-Haggkvist Conjecture for Outdegree Three

This file proves the residual degree-three hypothesis
`OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1.H1` by establishing the full
degree-three Caccetta-Haggkvist theorem (Y. O. Hamidoune, J. Combin. Theory Ser. B
43 (1987), 343-348) via a weighted order-girth inequality.

For any finite nonempty loopless digraph `G` with minimum outdegree at least `1`,
assign each vertex `u` the outdegree deficiency `defect G u = 3 - min (outdegree G u) 3`.
We prove by strong induction on the number of vertices that if `G` has no directed
cycle of length at most `K` (with `K >= 1`), then

  |V| + sum_{u in V} defect G u >= 3 * K + 1.

Passing to a sink strongly connected component reduces to the strongly connected case.
From any root `v`, the breadth-first out-balls `B k` satisfy the layer-growth invariant

  |B k| + sum_{u in B (k - 1)} defect G u >= 3 * k + 1

for all `k <= K - 1`: whenever `|L k| + defect(L (k - 1)) <= 2`, the deleted ball
`S = B (k - 1) \ {v}` retains minimum internal outdegree at least `1` and has strictly
fewer vertices, so the induction hypothesis on `S` restores the growth bound.
Double counting shows that some root `v` satisfies `sum_{u in N^-(v)} (1 + defect G u) >= 3`,
and disjointness of `N^-(v)` from `B (K - 1)` yields `|V| + defect(V) >= 3 * K + 1`.

When every vertex has outdegree at least `3`, all deficiencies vanish, forcing
`|V| >= 3 * K + 1` in the absence of a cycle of length at most `K = ceil(|V| / 3)`,
a contradiction.
-/

-- Credit: @carterleffen

namespace OMA.CH3

open Finset
open OMA.S_opg_caccetta_haggkvist_conjecture
open OMA.R_opg_caccetta_haggkvist_conjecture_R1

/-- Outdegree deficiency below `3` for a vertex `u` in `G`. -/
def defect {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (u : V) : ℕ :=
  3 - min (outdegree G u) 3

/-- Exterior out-boundary of a vertex set `A`. -/
private def nextLayer {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (A : Finset V) : Finset V :=
  Finset.univ.filter (fun y => y ∉ A ∧ ∃ x ∈ A, G.Adj x y)

/-- Forward breadth-first out-ball of radius `k` around `v`. -/
private def ball {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) : ℕ → Finset V
  | 0 => {v}
  | k + 1 => ball G v k ∪ nextLayer G (ball G v k)

/-- Exact distance layer `k` from `v`. -/
private def layer {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) : ℕ → Finset V
  | 0 => {v}
  | k + 1 => nextLayer G (ball G v k)

/-- Previous out-ball `B (k - 1)`, with `prevBall G v 0 = ∅`. -/
private def prevBall {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) : ℕ → Finset V
  | 0 => ∅
  | k + 1 => ball G v k

private lemma mem_nextLayer {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (A : Finset V) (y : V) :
    y ∈ nextLayer G A ↔ y ∉ A ∧ ∃ x ∈ A, G.Adj x y := by
  simp [nextLayer]

private lemma disjoint_ball_layer {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) (k : ℕ) :
    Disjoint (ball G v k) (layer G v (k + 1)) := by
  refine Finset.disjoint_left.mpr ?_
  intro y hyB hyL
  exact ((mem_nextLayer G (ball G v k) y).mp hyL).1 hyB

private lemma card_ball_succ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) (k : ℕ) :
    (ball G v (k + 1)).card = (ball G v k).card + (layer G v (k + 1)).card := by
  change (ball G v k ∪ layer G v (k + 1)).card = _
  exact Finset.card_union_of_disjoint (disjoint_ball_layer G v k)

private lemma ball_mono {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) : Monotone (ball G v) := by
  apply monotone_nat_of_le_succ
  intro k
  exact Finset.subset_union_left

private lemma self_mem_ball {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) (k : ℕ) : v ∈ ball G v k :=
  ball_mono G v (Nat.zero_le k) (Finset.mem_singleton_self v)

private lemma prevBall_subset_ball {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) (k : ℕ) : prevBall G v k ⊆ ball G v k := by
  cases k with
  | zero => exact Finset.empty_subset _
  | succ k => exact ball_mono G v (Nat.le_succ k)

private lemma adj_mem_ball_succ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) (k : ℕ) {x y : V} (hx : x ∈ ball G v k) (hxy : G.Adj x y) :
    y ∈ ball G v (k + 1) := by
  by_cases hy : y ∈ ball G v k
  · exact Finset.mem_union_left _ hy
  · exact Finset.mem_union_right _ ((mem_nextLayer G (ball G v k) y).mpr ⟨hy, x, hx, hxy⟩)

private lemma walk_of_mem_ball {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) (k : ℕ) {x : V} (hx : x ∈ ball G v k) :
    ∃ m ≤ k, ∃ f : ℕ → V, f 0 = v ∧ f m = x ∧ ∀ i < m, G.Adj (f i) (f (i + 1)) := by
  induction k generalizing x with
  | zero =>
    have hxv : x = v := Finset.mem_singleton.mp hx
    exact ⟨0, le_rfl, fun _ => v, rfl, hxv.symm, by simp⟩
  | succ k ih =>
    rcases Finset.mem_union.mp hx with hxB | hxL
    · obtain ⟨m, hm, f, h0, hm', hstep⟩ := ih hxB
      exact ⟨m, by omega, f, h0, hm', hstep⟩
    · obtain ⟨_, y, hyB, hyx⟩ := (mem_nextLayer G (ball G v k) x).mp hxL
      obtain ⟨m, hm, f, h0, hm', hstep⟩ := ih hyB
      let g : ℕ → V := fun i => if i = m + 1 then x else f i
      refine ⟨m + 1, by omega, g, ?_, ?_, ?_⟩
      · simp [g, h0]
      · simp [g]
      · intro i hi
        by_cases him : i = m
        · subst i
          simpa [g, hm'] using hyx
        · have hi1 : i ≠ m + 1 := by omega
          simpa [g, him, hi1] using hstep i (by omega)

private lemma not_adj_root_of_mem_ball {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (hloop : ∀ x, ¬ G.Adj x x) {K : ℕ}
    (hno : ¬ ∃ l ≤ K, HasDirectedCycleOfLength G l)
    (v : V) {j : ℕ} (hj : j + 1 ≤ K) {x : V} (hx : x ∈ ball G v j) :
    ¬ G.Adj x v := by
  intro hxv
  obtain ⟨m, hm, f, h0, hm', hstep⟩ := walk_of_mem_ball G v j hx
  let g : ℕ → V := fun i => if i = m + 1 then v else f i
  have hg0 : g 0 = v := by simp [g, h0]
  have hgm : g (m + 1) = g 0 := by simp [g, hg0]
  have hgstep : ∀ i < m + 1, G.Adj (g i) (g (i + 1)) := by
    intro i hi
    by_cases him : i = m
    · subst i
      simpa [g, hm'] using hxv
    · have hi1 : i ≠ m + 1 := by omega
      simpa [g, him, hi1] using hstep i (by omega)
  obtain ⟨l, hl, hcyc⟩ := cycle_of_closed_walk G hloop (m + 1) g (by omega) hgm hgstep
  exact hno ⟨l, by omega, hcyc⟩

private lemma exists_in_neighbor_of_strong {V : Type} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (hloop : ∀ x, ¬ G.Adj x x) (hdeg : ∀ x, 1 ≤ outdegree G x)
    (hstrong : ∀ x y : V, Relation.ReflTransGen G.Adj x y) (v : V) :
    ∃ u : V, G.Adj u v := by
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (hdeg v)
  have hvw : G.Adj v w := (Finset.mem_filter.mp hw).2
  have hwv : w ≠ v := fun h => hloop v (h ▸ hvw)
  rcases Relation.ReflTransGen.cases_tail (hstrong w v) with h | ⟨u, _, huv⟩
  · exact (hwv h.symm).elim
  · exact ⟨u, huv⟩

private lemma layer_nonempty_of_strong {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (hloop : ∀ x, ¬ G.Adj x x) (hdeg : ∀ x, 1 ≤ outdegree G x)
    (hstrong : ∀ x y : V, Relation.ReflTransGen G.Adj x y)
    {K : ℕ} (hno : ¬ ∃ l ≤ K, HasDirectedCycleOfLength G l)
    (v : V) {j : ℕ} (hj : j + 1 ≤ K) :
    (layer G v (j + 1)).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hclosed : ∀ x ∈ ball G v j, ∀ y, G.Adj x y → y ∈ ball G v j := by
    intro x hx y hxy
    have hy := adj_mem_ball_succ G v j hx hxy
    change y ∈ ball G v j ∪ layer G v (j + 1) at hy
    simpa [hemp] using hy
  have hall : ∀ z : V, z ∈ ball G v j := by
    intro z
    have hpath := hstrong v z
    induction hpath with
    | refl => exact self_mem_ball G v j
    | @tail a b _ hab ih => exact hclosed a ih b hab
  obtain ⟨u, huv⟩ := exists_in_neighbor_of_strong G hloop hdeg hstrong v
  exact not_adj_root_of_mem_ball G hloop hno v hj (hall u) huv

private lemma exists_vertex_inweight_ge_three {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] (hdeg : ∀ x, 1 ≤ outdegree G x) :
    ∃ v : V, 3 ≤ ∑ u ∈ Finset.univ.filter (fun u => G.Adj u v), (1 + defect G u) := by
  have hsum :
      (∑ v : V, ∑ u ∈ Finset.univ.filter (fun u => G.Adj u v), (1 + defect G u)) =
        ∑ u : V, outdegree G u * (1 + defect G u) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro u _
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    rfl
  have hterm : ∀ u : V, 3 ≤ outdegree G u * (1 + defect G u) := by
    intro u
    have hd := hdeg u
    rcases (show outdegree G u = 1 ∨ outdegree G u = 2 ∨ 3 ≤ outdegree G u by omega) with
      h | h | h
    · simp [defect, h]
    · simp [defect, h]
    · have hdef : defect G u = 0 := by dsimp [defect]; omega
      rw [hdef]
      omega
  have hge : 3 * Fintype.card V ≤
      ∑ v : V, ∑ u ∈ Finset.univ.filter (fun u => G.Adj u v), (1 + defect G u) := by
    rw [hsum]
    calc
      3 * Fintype.card V = ∑ _u : V, 3 := by simp [Nat.mul_comm]
      _ ≤ ∑ u : V, outdegree G u * (1 + defect G u) := Finset.sum_le_sum fun u _ => hterm u
  by_contra! hall
  have hlt :
      (∑ v : V, ∑ u ∈ Finset.univ.filter (fun u => G.Adj u v), (1 + defect G u)) ≤
        2 * Fintype.card V := by
    calc
      (∑ v : V, ∑ u ∈ Finset.univ.filter (fun u => G.Adj u v), (1 + defect G u)) ≤
          ∑ _v : V, 2 := Finset.sum_le_sum fun v _ => by have := hall v; omega
      _ = 2 * Fintype.card V := by simp [Nat.mul_comm]
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  omega

private lemma layer_one_eq_outNeighbors {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (hloop : ∀ x, ¬ G.Adj x x) (v : V) :
    layer G v 1 = Finset.univ.filter (G.Adj v) := by
  ext y
  simp only [layer, mem_nextLayer, ball, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨_, x, rfl, hxy⟩
    exact hxy
  · intro hvy
    exact ⟨fun h => hloop v (h ▸ hvy), v, rfl, hvy⟩

private lemma outdegree_induced_eq_of_subset {V : Type} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (S : Finset V) (x : S)
    (hx : ∀ y, G.Adj x.1 y → y ∈ S) :
    @outdegree S _ ⟨fun a b => G.Adj a.1 b.1⟩ (fun a b => ‹DecidableRel G.Adj› a.1 b.1) x =
      outdegree G x.1 := by
  unfold outdegree
  apply Finset.card_bij (fun y _ => y.1)
  · intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
  · intro a _ b _ hab
    exact Subtype.ext hab
  · intro y hy
    have hadj := (Finset.mem_filter.mp hy).2
    exact ⟨⟨y, hx y hadj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩

private lemma outdegree_le_induced_add_outside {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (S E : Finset V) (x : S)
    (hx : ∀ y, G.Adj x.1 y → y ∈ S ∨ y ∈ E) :
    outdegree G x.1 ≤
      @outdegree S _ ⟨fun a b => G.Adj a.1 b.1⟩ (fun a b => ‹DecidableRel G.Adj› a.1 b.1) x +
        E.card := by
  let D : Digraph S := ⟨fun a b => G.Adj a.1 b.1⟩
  let : DecidableRel D.Adj := fun a b => ‹DecidableRel G.Adj› a.1 b.1
  let e : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : Finset.univ.filter (G.Adj x.1) ⊆
      (Finset.univ.filter (D.Adj x)).map e ∪ E := by
    intro y hy
    have hxy := (Finset.mem_filter.mp hy).2
    rcases hx y hxy with hyS | hyE
    · exact Finset.mem_union_left _ (Finset.mem_map.mpr
        ⟨⟨y, hyS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩, rfl⟩)
    · exact Finset.mem_union_right _ hyE
  have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  simpa only [Finset.card_map, outdegree] using hle

/-- **Weighted order-girth lower bound.** Any nonempty loopless digraph with minimum
outdegree at least `1` and no directed cycle of length at most `K` (`1 ≤ K`) has
`|V| + ∑ u, defect G u ≥ 3 * K + 1`. -/
theorem weighted_order_ge (K : ℕ) (hK : 1 ≤ K) :
    ∀ (n : ℕ) (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj],
      Fintype.card V = n →
      (∀ x, ¬ G.Adj x x) →
      (∀ x, 1 ≤ outdegree G x) →
      (¬ ∃ l ≤ K, HasDirectedCycleOfLength G l) →
      3 * K + 1 ≤ Fintype.card V + ∑ u : V, defect G u := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ G _ hcard hloop hdeg hno
    classical
    -- Reduce to a strongly connected digraph via a sink component.
    obtain ⟨C, hCne, hCclosed, hCstrong⟩ := OMA.CHCore.exists_sink_component G
    by_cases hCsmall : C.card < n
    · let DC : Digraph C := ⟨fun a b => G.Adj a.1 b.1⟩
      let decDC : DecidableRel DC.Adj := fun a b => ‹DecidableRel G.Adj› a.1 b.1
      let : Nonempty C := hCne.to_subtype
      let : DecidableRel DC.Adj := decDC
      have hCdeg_eq : ∀ x : C, outdegree DC x = outdegree G x.1 :=
        fun x => OMA.CHCore.outdegree_induced_of_closed G C hCclosed x
      have hCdef_eq : ∀ x : C, defect DC x = defect G x.1 := by
        intro x
        simp only [defect, hCdeg_eq x]
      have hCno : ¬ ∃ l ≤ K, HasDirectedCycleOfLength DC l := by
        rintro ⟨l, hl, hc⟩
        exact hno ⟨l, hl, OMA.CHCore.map_cycle ⟨Subtype.val, Subtype.val_injective⟩
          (fun _ _ h => h) hc⟩
      have hCbound := ih C.card hCsmall C DC (Fintype.card_coe C)
        (fun x => hloop x.1)
        (fun x => by rw [hCdeg_eq x]; exact hdeg x.1)
        hCno
      have hCcard_le : C.card ≤ Fintype.card V := Finset.card_le_univ C
      have hCsum_le : (∑ x : C, defect DC x) ≤ ∑ u : V, defect G u := by
        calc
          (∑ x : C, defect DC x) = ∑ x : C, defect G x.1 :=
            Finset.sum_congr rfl fun x _ => hCdef_eq x
          _ = ∑ u ∈ C, defect G u := by
            simpa using (Finset.sum_coe_sort C (fun u => defect G u))
          _ ≤ ∑ u : V, defect G u :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ C)
      rw [Fintype.card_coe] at hCbound
      omega
    · have hCuniv : C = Finset.univ := Finset.eq_univ_of_card C (by
        have hle := Finset.card_le_univ C
        omega)
      have hlift : ∀ a b : C,
          Relation.ReflTransGen (fun u v : C => G.Adj u.1 v.1) a b →
            Relation.ReflTransGen G.Adj a.1 b.1 := by
        intro a b hp
        induction hp with
        | refl => exact .refl
        | @tail c d _ hcd ihp => exact ihp.tail hcd
      have hstrong : ∀ x y : V, Relation.ReflTransGen G.Adj x y := by
        intro x y
        have hx : x ∈ C := hCuniv.symm ▸ Finset.mem_univ x
        have hy : y ∈ C := hCuniv.symm ▸ Finset.mem_univ y
        exact hlift ⟨x, hx⟩ ⟨y, hy⟩ (hCstrong ⟨x, hx⟩ ⟨y, hy⟩)
      -- Pick a root whose in-neighborhood has weighted mass at least 3.
      obtain ⟨v, hv⟩ := exists_vertex_inweight_ge_three G hdeg
      -- Prove the BFS ball-growth invariant P(k) for all k ≤ K - 1.
      have hball : ∀ k ≤ K - 1,
          3 * k + 1 ≤ (ball G v k).card + ∑ u ∈ prevBall G v k, defect G u := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k ihk =>
          intro hk
          cases k with
          | zero =>
            simp [ball, prevBall]
          | succ m =>
            cases m with
            | zero =>
              rw [card_ball_succ, layer_one_eq_outNeighbors G hloop v]
              have hB0 : (ball G v 0).card = 1 := by simp [ball]
              have hP1 : (∑ u ∈ prevBall G v 1, defect G u) = defect G v := by
                simp [prevBall, ball]
              rw [hB0, hP1]
              change 4 ≤ 1 + outdegree G v + defect G v
              dsimp [defect]
              omega
            | succ j =>
              have hj1 : j + 1 ≤ K - 1 := by omega
              have hprev := ihk (j + 1) (by omega) hj1
              have hprev2 := ihk j (by omega) (by omega)
              set q := (layer G v (j + 2)).card
              set p := ∑ u ∈ layer G v (j + 1), defect G u
              have hBsplit : (ball G v (j + 2)).card = (ball G v (j + 1)).card + q :=
                card_ball_succ G v (j + 1)
              have hWsplit :
                  (∑ u ∈ prevBall G v (j + 2), defect G u) =
                    (∑ u ∈ prevBall G v (j + 1), defect G u) + p := by
                change (∑ u ∈ ball G v j ∪ layer G v (j + 1), defect G u) = _
                rw [Finset.sum_union (disjoint_ball_layer G v j)]
                rfl
              by_cases hbig : 3 ≤ q + p
              · rw [hBsplit, hWsplit]
                omega
              · have hqpos : 1 ≤ q :=
                  Finset.card_pos.mpr (layer_nonempty_of_strong G hloop hdeg hstrong hno v
                    (by omega))
                let S : Finset V := (ball G v (j + 1)).erase v
                have hvBj : v ∈ ball G v j := self_mem_ball G v j
                have hvBj1 : v ∈ ball G v (j + 1) := self_mem_ball G v (j + 1)
                have hSne : S.Nonempty := by
                  obtain ⟨w, hw⟩ := Finset.card_pos.mp (hdeg v)
                  have hvw : G.Adj v w := (Finset.mem_filter.mp hw).2
                  have hwv : w ≠ v := fun h => hloop v (h ▸ hvw)
                  have hwB1 : w ∈ ball G v 1 := adj_mem_ball_succ G v 0
                    (Finset.mem_singleton_self v) hvw
                  exact ⟨w, Finset.mem_erase.mpr
                    ⟨hwv, ball_mono G v (show 1 ≤ j + 1 by omega) hwB1⟩⟩
                have hSlt : S.card < n := by
                  have h1 : S.card + 1 = (ball G v (j + 1)).card :=
                    Finset.card_erase_add_one hvBj1
                  have h2 : (ball G v (j + 1)).card ≤ n := by
                    rw [← hcard]
                    exact Finset.card_le_univ _
                  omega
                -- Partition S into inner vertices (B j \ {v}) and frontier L (j + 1).
                let S0 : Finset V := (ball G v j).erase v
                have hS0L_disj : Disjoint S0 (layer G v (j + 1)) :=
                  Disjoint.mono_left (Finset.erase_subset v _) (disjoint_ball_layer G v j)
                have hS_eq : S = S0 ∪ layer G v (j + 1) := by
                  ext x
                  simp only [S, S0, Finset.mem_erase, Finset.mem_union]
                  change (x ≠ v ∧ x ∈ ball G v j ∪ layer G v (j + 1)) ↔ _
                  rw [Finset.mem_union]
                  constructor
                  · rintro ⟨hxv, hxB | hxL⟩
                    · exact Or.inl ⟨hxv, hxB⟩
                    · exact Or.inr hxL
                  · rintro (⟨hxv, hxB⟩ | hxL)
                    · exact ⟨hxv, Or.inl hxB⟩
                    · exact ⟨fun h => (Finset.disjoint_left.mp (disjoint_ball_layer G v j)
                        hvBj (h ▸ hxL)), Or.inr hxL⟩
                let DS : Digraph S := ⟨fun a b => G.Adj a.1 b.1⟩
                let decDS : DecidableRel DS.Adj := fun a b => ‹DecidableRel G.Adj› a.1 b.1
                let : Nonempty S := hSne.to_subtype
                let : DecidableRel DS.Adj := decDS
                have hSno : ¬ ∃ l ≤ K, HasDirectedCycleOfLength DS l := by
                  rintro ⟨l, hl, hc⟩
                  exact hno ⟨l, hl, OMA.CHCore.map_cycle ⟨Subtype.val, Subtype.val_injective⟩
                    (fun _ _ h => h) hc⟩
                have hS0_out : ∀ x : S, x.1 ∈ S0 → outdegree DS x = outdegree G x.1 := by
                  intro x hx0
                  apply outdegree_induced_eq_of_subset G S x
                  intro y hxy
                  have hxBj : x.1 ∈ ball G v j := (Finset.mem_erase.mp hx0).2
                  have hyBj1 : y ∈ ball G v (j + 1) := adj_mem_ball_succ G v j hxBj hxy
                  have hyv : y ≠ v := by
                    intro hyv
                    rw [hyv] at hxy
                    exact not_adj_root_of_mem_ball G hloop hno v (by omega) hxBj hxy
                  exact Finset.mem_erase.mpr ⟨hyv, hyBj1⟩
                have hL_out : ∀ x : S, x.1 ∈ layer G v (j + 1) →
                    outdegree G x.1 ≤ outdegree DS x + q := by
                  intro x hxL
                  apply outdegree_le_induced_add_outside G S (layer G v (j + 2)) x
                  intro y hxy
                  have hxBj1 : x.1 ∈ ball G v (j + 1) := (Finset.mem_erase.mp x.2).2
                  have hyBj2 : y ∈ ball G v (j + 2) := adj_mem_ball_succ G v (j + 1) hxBj1 hxy
                  change y ∈ ball G v (j + 1) ∪ layer G v (j + 2) at hyBj2
                  rcases Finset.mem_union.mp hyBj2 with hyB | hyL
                  · have hyv : y ≠ v := by
                      intro hyv
                      rw [hyv] at hxy
                      exact not_adj_root_of_mem_ball G hloop hno v (by omega) hxBj1 hxy
                    exact Or.inl (Finset.mem_erase.mpr ⟨hyv, hyB⟩)
                  · exact Or.inr hyL
                have hSdeg : ∀ x : S, 1 ≤ outdegree DS x := by
                  intro x
                  have hxS : x.1 ∈ S0 ∪ layer G v (j + 1) := hS_eq ▸ x.2
                  rcases Finset.mem_union.mp hxS with hx0 | hxL
                  · rw [hS0_out x hx0]
                    exact hdeg x.1
                  · have hle := hL_out x hxL
                    have hdef_le : defect G x.1 ≤ p :=
                      Finset.single_le_sum (f := fun u => defect G u) (fun _ _ => Nat.zero_le _) hxL
                    dsimp [defect] at hdef_le
                    omega
                have hSbound := ih S.card hSlt S DS (Fintype.card_coe S)
                  (fun x => hloop x.1) hSdeg hSno
                rw [Fintype.card_coe] at hSbound
                -- Upper bound the total deficiency of DS on S0 and L (j + 1).
                let fS : V → ℕ := fun u => if hu : u ∈ S then defect DS ⟨u, hu⟩ else 0
                have hsum_eq : (∑ x : S, defect DS x) = ∑ u ∈ S, fS u := by
                  rw [← Finset.sum_coe_sort S fS]
                  refine Finset.sum_congr rfl ?_
                  intro x _
                  simp [fS, x.2]
                have hsum_S0 : (∑ u ∈ S0, fS u) ≤ ∑ u ∈ ball G v j, defect G u := by
                  calc
                    (∑ u ∈ S0, fS u) = ∑ u ∈ S0, defect G u := by
                      refine Finset.sum_congr rfl ?_
                      intro u hu0
                      have huS : u ∈ S := hS_eq ▸ Finset.mem_union_left _ hu0
                      simp only [fS, dif_pos huS, defect, hS0_out ⟨u, huS⟩ hu0]
                    _ ≤ ∑ u ∈ ball G v j, defect G u :=
                      Finset.sum_le_sum_of_subset (Finset.erase_subset v _)
                have hsum_L : (∑ u ∈ layer G v (j + 1), fS u) ≤
                    p + q * (layer G v (j + 1)).card := by
                  calc
                    (∑ u ∈ layer G v (j + 1), fS u) ≤
                        ∑ u ∈ layer G v (j + 1), (defect G u + q) := by
                      refine Finset.sum_le_sum ?_
                      intro u huL
                      have huS : u ∈ S := hS_eq ▸ Finset.mem_union_right _ huL
                      simp only [fS, dif_pos huS]
                      have hle : outdegree G u ≤ outdegree DS ⟨u, huS⟩ + q :=
                        hL_out ⟨u, huS⟩ huL
                      dsimp [defect]
                      omega
                    _ = p + q * (layer G v (j + 1)).card := by
                      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
                have hsum_S : (∑ x : S, defect DS x) ≤
                    (∑ u ∈ ball G v j, defect G u) + p + q * (layer G v (j + 1)).card := by
                  rw [hsum_eq, hS_eq, Finset.sum_union hS0L_disj]
                  omega
                set a := S0.card
                set c := (layer G v (j + 1)).card
                set tau := ∑ u ∈ ball G v j, defect G u
                have hScard : S.card = a + c := by
                  rw [hS_eq, Finset.card_union_of_disjoint hS0L_disj]
                have hBjcard : (ball G v j).card = a + 1 := (Finset.card_erase_add_one hvBj).symm
                have hBj1card : (ball G v (j + 1)).card = a + 1 + c := by
                  rw [card_ball_succ, hBjcard]
                have htau_ge : (∑ u ∈ prevBall G v j, defect G u) ≤ tau :=
                  Finset.sum_le_sum_of_subset (prevBall_subset_ball G v j)
                have hprev2' : 3 * j ≤ a + tau := by omega
                have hSbound' : 3 * K + 1 ≤ a + c + tau + p + q * c := by omega
                rw [hBsplit, hWsplit, hBj1card]
                change 3 * (j + 2) + 1 ≤ a + 1 + c + q + (tau + p)
                rcases (show q = 1 ∨ q = 2 by omega) with hq | hq
                · rw [hq] at hSbound' ⊢
                  omega
                · rw [hq] at hSbound' ⊢
                  omega
      -- Combine the ball bound at K - 1 with the disjoint in-neighborhood of v.
      have hBK := hball (K - 1) le_rfl
      let I : Finset V := Finset.univ.filter (fun u => G.Adj u v)
      have hdisj : Disjoint (ball G v (K - 1)) I := by
        refine Finset.disjoint_left.mpr ?_
        intro u huB huI
        exact not_adj_root_of_mem_ball G hloop hno v (by omega) huB (Finset.mem_filter.mp huI).2
      have hdisj_prev : Disjoint (prevBall G v (K - 1)) I :=
        Disjoint.mono_left (prevBall_subset_ball G v (K - 1)) hdisj
      have hcard_sum : (ball G v (K - 1)).card + I.card ≤ Fintype.card V := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_univ _
      have hdef_sum :
          (∑ u ∈ prevBall G v (K - 1), defect G u) + (∑ u ∈ I, defect G u) ≤
            ∑ u : V, defect G u := by
        rw [← Finset.sum_union hdisj_prev]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have hv' : 3 ≤ I.card + ∑ u ∈ I, defect G u := by
        have hsplit : (∑ u ∈ I, (1 + defect G u)) = I.card + ∑ u ∈ I, defect G u := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        simpa only [I, hsplit] using hv
      omega

/-- **Caccetta-Haggkvist theorem for outdegree three (Hamidoune 1987).** Every finite
nonempty loopless digraph with minimum outdegree at least `3` has a directed cycle of
length at most `⌈|V| / 3⌉₊`. -/
theorem caccetta_haggkvist_three {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (hloop : ∀ x, ¬ G.Adj x x) (hdeg : ∀ x, 3 ≤ outdegree G x) :
    ∃ k, k ≤ ⌈(Fintype.card V : ℚ) / 3⌉₊ ∧ HasDirectedCycleOfLength G k := by
  let K := ⌈(Fintype.card V : ℚ) / 3⌉₊
  have hbudget : Fintype.card V ≤ 3 * K := by
    have hq : (Fintype.card V : ℚ) / 3 ≤ (K : ℚ) := Nat.le_ceil _
    have hmul : (Fintype.card V : ℚ) ≤ (K : ℚ) * 3 := (div_le_iff₀ (by norm_num)).mp hq
    have hnat : Fintype.card V ≤ K * 3 := by exact_mod_cast hmul
    omega
  have hK : 1 ≤ K := by
    have hpos : 0 < Fintype.card V := Fintype.card_pos
    omega
  by_contra hno
  have hbound := weighted_order_ge K hK (Fintype.card V) V G rfl hloop
    (fun x => by have := hdeg x; omega) hno
  have hzero : (∑ u : V, defect G u) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro u _
    have hu := hdeg u
    dsimp [defect]
    omega
  rw [hzero, add_zero] at hbound
  omega

end OMA.CH3

theorem OMA.solution : OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1.H1 := by
  intro V _ _ G _ hloop hreg _ _ _ _ _ _
  exact OMA.CH3.caccetta_haggkvist_three G hloop (fun x => (hreg x).ge)
