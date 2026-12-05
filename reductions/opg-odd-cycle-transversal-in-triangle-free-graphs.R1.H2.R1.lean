import OMAReductions.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1

/-!
# Structural & Density Reduction for Erdős's `n²/25` Odd-Cycle Transversal Conjecture

This file proves five classical and sharp subcases of Erdős's conjecture (`D₂(G) ≤ n²/25` for
every triangle-free graph `G` on `n` vertices) with **zero asymptotic error** (valid for every
finite `n`), and combines them via strong induction on `n` to strictly reduce both
`OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1.H2` (`|E(G)| > 2n²/25`) and the
full original conjecture `OMA.S_opg_odd_cycle_transversal_in_triangle_free_graphs.main` to a
much narrower hypothesis `H_narrow`.

## Proved Theorems (all exact, finite `n`, zero `sorry`)

1. `dense_case` (**Erdős–Faudree–Pach–Spencer / Erdős–Győri–Simonovits dense threshold**):
   `|E(G)| ≥ n²/5  →  D₂(G) ≤ n²/25`.
   Proof: Averaging the neighborhood bipartition `(N(v), V \ N(v))` over all `v ∈ V` and
   applying Cauchy–Schwarz to `∑ d(u)² ≥ 4m²/n` gives `D₂(G) ≤ m - 4m²/n² ≤ n²/25`.

2. `sparse_c4_case` (**EFPS `C₄` / `tr(A⁴)` low-density threshold**):
   `|E(G)| ≤ 43n²/500 (= 0.086 n²)  →  D₂(G) ≤ n²/25`.
   Strictly improves `R1.H1` (`2n²/25 = 40n²/500 = 0.08 n²`) and matches the exact pre-flag-algebra
   lower density bound (`d ≤ 0.172`).
   Proof: For an adjacent pair `(u, v)`, `N(u)` and `N(v)` are disjoint independent sets; averaging
   over all bipartitions of `V \ (N(u) ∪ N(v))` yields `D₂(G) ≤ (m - e(N(u), N(v))) / 2`.
   Summing `e(N(u), N(v))` over all `2m` ordered edges equals `tr(A⁴) = ∑_{(v,x) ∉ E} codeg(v,x)²`
   (including diagonal `(v,v)`), and Cauchy–Schwarz over the `n² - 2m` non-adjacent ordered pairs
   gives `D₂(G) ≤ (m - 8m³/(n²(n² - 2m))) / 2 ≤ n²/25` for `m ≤ 43n²/500`.

3. `mantel` & `large_indep_case` / `max_deg_case`:
   Every triangle-free graph satisfies `4|E(G)| ≤ n²` (Mantel's theorem); hence any independent set
   `I` with `|I| ≥ 3n/5` (in particular any vertex with `d(v) ≥ 3n/5`) gives `D₂(G) ≤ e(V \ I) ≤
   (n - |I|)²/4 ≤ n²/25`.

4. `andrasfai_erdos_sos` (**Andrásfai–Erdős–Sós Theorem, 1974**):
   If `G` is triangle-free and `δ(G) > 2n/5`, then `G` is bipartite (`D₂(G) = 0 ≤ n²/25`).
   Proof: A minimum-length odd closed walk `c` has length `L ≥ 5`, and every vertex `x ∈ V` has
   at most 2 neighbors on `c` (else 3 neighbors partition `c` into 3 arcs of lengths `≥ 2`, one
   of which is odd and produces a strictly shorter odd closed walk via `x`). Double-counting gives
   `L · δ(G) ≤ 2n`, contradicting `δ(G) > 2n/5`.

5. `vertex_induction_step` (**Minimum-degree vertex reduction**):
   If `G` has a vertex `v` with `d(v) ≤ (4n - 2)/25`, deleting `v`, applying the induction
   hypothesis to `G - v` (recovering a 2-coloring via `odd_cycle_free_iff_colorable_two`), and
   greedily inserting `v` adds at most `⌊d(v)/2⌋ ≤ (2n - 1)/25` monochromatic edges, yielding
   `(n - 1)²/25 + (2n - 1)/25 = n²/25`.

## Resulting Reduction

`H_narrow_implies_main` and `H_narrow_implies_H2` reduce `R1.H2` to triangle-free graphs with:
* `43n²/500 < |E(G)| < n²/5`,
* `α(G) < 3n/5` (and hence `Δ(G) < 3n/5`),
* `(4n - 2)/25 < δ(G) ≤ 2n/5`.
-/

-- Reduction opg-odd-cycle-transversal-in-triangle-free-graphs.R1.H2.R1 of step opg-odd-cycle-transversal-in-triangle-free-graphs.R1.H2
-- Credit: @Balllvin

namespace OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1_H2_R1

open Finset SimpleGraph

/-- Narrowed hypothesis remaining after discharging dense (`≥ n²/5`), sparse-`C₄` (`≤ 43n²/500`),
    large independent set (`α ≥ 3n/5`), high min-degree (`δ > 2n/5`, Andrásfai–Erdős–Sós),
    and low min-degree (`δ ≤ (4n - 2)/25`, vertex induction) cases. -/
private def H_narrow : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.CliqueFree 3 →
    43 * (Fintype.card V : ℝ) ^ 2 / 500 < (G.edgeSet.ncard : ℝ) →
    (G.edgeSet.ncard : ℝ) < (Fintype.card V : ℝ) ^ 2 / 5 →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) → (I.card : ℝ) < 3 * (Fintype.card V : ℝ) / 5) →
    (∃ v : V, ((G.neighborSet v).ncard : ℝ) ≤ 2 * (Fintype.card V : ℝ) / 5) →
    (∀ v : V, (4 * (Fintype.card V : ℝ) - 2) / 25 < ((G.neighborSet v).ncard : ℝ)) →
    ∃ S : Finset (Sym2 V), (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 ∧
      ∀ (v : V) (c : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
        c.IsCycle → Even c.length

section Helpers

variable {V : Type}

/-- Triangle-free helper: adjacent vertices share no common neighbor. -/
private lemma not_adj_of_cliqueFree_three {G : SimpleGraph V} (hcf : G.CliqueFree 3)
    {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) : ¬ G.Adj b c := by
  classical
  intro hbc
  exact hcf {a, b, c} (by
    rw [isNClique_iff]
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact hab
      · exact hac
      · exact hab.symm
      · exact (hxy rfl).elim
      · exact hbc
      · exact hac.symm
      · exact hbc.symm
      · exact (hxy rfl).elim
    · rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hbc.ne]
      · simp [hab.ne, hac.ne])

/-- Monochromatic edges of `G` under a 2-coloring `c : V → Bool`. -/
private def monoEdges [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) :
    Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => Sym2.lift ⟨fun u v => decide (c u = c v),
    fun u v => by simp [eq_comm]⟩ e)

private lemma mem_monoEdges_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → Bool) (u v : V) :
    s(u, v) ∈ monoEdges G c ↔ G.Adj u v ∧ c u = c v := by
  simp [monoEdges, mem_edgeFinset]

private lemma monoEdges_subset_edgeFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → Bool) :
    monoEdges G c ⊆ G.edgeFinset :=
  filter_subset _ _

private lemma deleteEdges_monoEdges_colorable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → Bool) :
    (G.deleteEdges (monoEdges G c : Set (Sym2 V))).Colorable 2 := by
  refine ⟨⟨fun v => if c v then 0 else 1, ?_⟩⟩
  intro u v huv
  simp only [deleteEdges_adj, Finset.mem_coe, mem_monoEdges_iff, not_and] at huv
  have hne : c u ≠ c v := huv.2 huv.1
  cases hcu : c u <;> cases hcv : c v <;> simp_all

private lemma deleteEdges_monoEdges_even_cycles [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → Bool) :
    ∀ (v : V) (w : (G.deleteEdges (monoEdges G c : Set (Sym2 V))).Walk v v),
      w.IsCycle → Even w.length := by
  have hcol := deleteEdges_monoEdges_colorable G c
  have hall := SimpleGraph.two_colorable_iff_forall_loop_even.mp hcol
  intro v w _
  exact hall v w

private lemma two_mul_card_monoEdges [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) :
    2 * (monoEdges G c).card =
      ∑ u : V, ((G.neighborFinset u).filter (fun v => c u = c v)).card := by
  let H : SimpleGraph V := G.deleteEdges ((G.edgeFinset \ monoEdges G c : Finset (Sym2 V)) : Set (Sym2 V))
  let _ : DecidableRel H.Adj := fun u v => by
    dsimp [H, deleteEdges_adj]
    infer_instance
  have hH_adj : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ c u = c v := by
    intro u v
    simp only [H, deleteEdges_adj, Finset.mem_coe, mem_sdiff, mem_edgeFinset, mem_monoEdges_iff]
    tauto
  have hH_edge : H.edgeFinset = monoEdges G c := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_edgeFinset, mem_edgeSet, mem_monoEdges_iff, hH_adj]
  have hH_deg : ∀ u, H.degree u = ((G.neighborFinset u).filter (fun v => c u = c v)).card := by
    intro u
    rw [← card_neighborFinset_eq_degree]
    congr 1
    ext v
    simp [mem_neighborFinset, hH_adj]
  have hhand := H.sum_degrees_eq_twice_card_edges
  rw [hH_edge] at hhand
  rw [← hhand]
  exact Finset.sum_congr rfl (fun u _ => hH_deg u)

private lemma edgeSet_ncard_eq_edgeFinset_card [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeSet.ncard = G.edgeFinset.card := by
  rw [← Set.ncard_coe_finset G.edgeFinset, coe_edgeFinset]

/-- Cauchy-Schwarz on a Finset of natural numbers: `(∑ f)^2 ≤ |s| * ∑ f^2`. -/
private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, (f i) ^ 2 := by
  have h : (∑ i ∈ s, (f i : ℤ)) ^ 2 ≤ (s.card : ℤ) * ∑ i ∈ s, (f i : ℤ) ^ 2 := by
    have hnn : (0 : ℤ) ≤ ∑ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hexp : ∑ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
        2 * ((s.card : ℤ) * ∑ i ∈ s, (f i : ℤ) ^ 2 - (∑ i ∈ s, (f i : ℤ)) ^ 2) := by
      have h1 : ∀ i j, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
          (f i : ℤ) ^ 2 + (f j : ℤ) ^ 2 - 2 * ((f i : ℤ) * (f j : ℤ)) := fun i j => by ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    linarith
  exact_mod_cast h

private lemma four_mul_sq_edges_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    4 * G.edgeFinset.card ^ 2 ≤ Fintype.card V * ∑ u : V, (G.degree u) ^ 2 := by
  have hcs := sq_sum_le_card_mul_sum_sq Finset.univ (fun u : V => G.degree u)
  rw [G.sum_degrees_eq_twice_card_edges, Finset.card_univ] at hcs
  linarith

end Helpers

section Theorem1Dense

/-- **Theorem 1 (Dense case, `|E(G)| ≥ n²/5`)**:
    Every triangle-free graph on `n` vertices with at least `n²/5` edges can be made bipartite by
    deleting at most `n²/25` edges. -/
private theorem dense_case {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3)
    (hdense : (Fintype.card V : ℝ) ^ 2 / 5 ≤ (G.edgeSet.ncard : ℝ)) :
    ∃ S : Finset (Sym2 V), (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 ∧
      ∀ (v : V) (c : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
        c.IsCycle → Even c.length := by
  set n := Fintype.card V
  set m := G.edgeFinset.card
  rw [edgeSet_ncard_eq_edgeFinset_card] at hdense
  by_cases hn0 : n = 0
  · refine ⟨∅, by simp [hn0], ?_⟩
    intro v
    exact (Fintype.card_eq_zero_iff.mp hn0).elim v
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  let cv : V → (V → Bool) := fun v x => decide (G.Adj v x)
  have hmono_eq : ∀ v : V,
      2 * (monoEdges G (cv v)).card + 2 * ∑ u ∈ G.neighborFinset v, G.degree u = 2 * m := by
    intro v
    rw [two_mul_card_monoEdges]
    have hsplit : ∀ x : V,
        ((G.neighborFinset x).filter (fun y => cv v x = cv v y)).card =
          if G.Adj v x then 0
          else G.degree x - ((G.neighborFinset x).filter (fun y => G.Adj v y)).card := by
      intro x
      by_cases hvx : G.Adj v x
      · rw [if_pos hvx, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y hy
        rw [mem_neighborFinset] at hy
        have hvy := not_adj_of_cliqueFree_three hcf hvx.symm hy
        simp [cv, hvx, hvy]
      · rw [if_neg hvx]
        have hsub : ((G.neighborFinset x).filter (fun y => cv v x = cv v y)) =
            (G.neighborFinset x).filter (fun y => ¬ G.Adj v y) := by
          ext y; simp [cv, hvx]
        rw [hsub]
        have hadd : ((G.neighborFinset x).filter (fun y => G.Adj v y)).card +
            ((G.neighborFinset x).filter (fun y => ¬ G.Adj v y)).card =
            (G.neighborFinset x).card := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
          congr 1; ext y; simp; tauto
        rw [card_neighborFinset_eq_degree] at hadd
        omega
    have hsum_add :
        (∑ x : V, ((G.neighborFinset x).filter (fun y => cv v x = cv v y)).card) +
        (∑ x : V, if G.Adj v x then G.degree x else ((G.neighborFinset x).filter (fun y => G.Adj v y)).card)
        = 2 * m := by
      rw [← Finset.sum_add_distrib, ← G.sum_degrees_eq_twice_card_edges]
      apply Finset.sum_congr rfl
      intro x _
      rw [hsplit x]
      by_cases hvx : G.Adj v x
      · simp [hvx]
      · rw [if_neg hvx, if_neg hvx]
        have hle : ((G.neighborFinset x).filter (fun y => G.Adj v y)).card ≤ G.degree x := by
          rw [← card_neighborFinset_eq_degree]
          exact card_filter_le _ _
        omega
    have hsecond :
        (∑ x : V, if G.Adj v x then G.degree x else ((G.neighborFinset x).filter (fun y => G.Adj v y)).card)
        = 2 * ∑ u ∈ G.neighborFinset v, G.degree u := by
      have h1 : (∑ x : V, if G.Adj v x then G.degree x else 0) =
          ∑ u ∈ G.neighborFinset v, G.degree u := by
        rw [← Finset.sum_filter]
        congr 1; ext x; simp [mem_neighborFinset]
      have h2 : (∑ x : V, if G.Adj v x then 0 else ((G.neighborFinset x).filter (fun y => G.Adj v y)).card) =
          ∑ u ∈ G.neighborFinset v, G.degree u := by
        have hzero : ∀ x : V, G.Adj v x → ((G.neighborFinset x).filter (fun y => G.Adj v y)).card = 0 := by
          intro x hvx
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro y hy hvy
          rw [mem_neighborFinset] at hy
          exact not_adj_of_cliqueFree_three hcf hvx hvy hy
        have heq : (∑ x : V, if G.Adj v x then 0 else ((G.neighborFinset x).filter (fun y => G.Adj v y)).card) =
            ∑ x : V, ((G.neighborFinset x).filter (fun y => G.Adj v y)).card := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases hvx : G.Adj v x
          · simp [hvx, hzero x hvx]
          · simp [hvx]
        rw [heq]
        calc ∑ x : V, ((G.neighborFinset x).filter (fun y => G.Adj v y)).card
            = ∑ x : V, ∑ y ∈ G.neighborFinset v, if G.Adj x y then 1 else 0 := by
              apply Finset.sum_congr rfl; intro x _
              rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
              have : (G.neighborFinset x).filter (fun y => G.Adj v y) =
                  (G.neighborFinset v).filter (fun y => G.Adj x y) := by
                ext y; simp [mem_neighborFinset, and_comm]
              rw [this, Finset.sum_filter]
          _ = ∑ y ∈ G.neighborFinset v, ∑ x : V, if G.Adj x y then 1 else 0 := Finset.sum_comm
          _ = ∑ y ∈ G.neighborFinset v, G.degree y := by
              apply Finset.sum_congr rfl; intro y _
              rw [← card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, ← Finset.sum_filter]
              congr 1; ext x; simp [mem_neighborFinset, adj_comm]
      have hcomb : ∀ x : V,
          (if G.Adj v x then G.degree x else ((G.neighborFinset x).filter (fun y => G.Adj v y)).card) =
          (if G.Adj v x then G.degree x else 0) +
          (if G.Adj v x then 0 else ((G.neighborFinset x).filter (fun y => G.Adj v y)).card) := by
        intro x; split_ifs <;> omega
      simp_rw [hcomb, Finset.sum_add_distrib, h1, h2]
      ring
    linarith
  have hsum_all :
      (∑ v : V, (monoEdges G (cv v)).card) + (∑ u : V, (G.degree u) ^ 2) = n * m := by
    have h1 : ∑ v : V, ((monoEdges G (cv v)).card + ∑ u ∈ G.neighborFinset v, G.degree u) =
        ∑ _v : V, m := by
      apply Finset.sum_congr rfl
      intro v _
      have := hmono_eq v
      omega
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
    have h2 : ∑ v : V, ∑ u ∈ G.neighborFinset v, G.degree u = ∑ u : V, (G.degree u) ^ 2 := by
      calc ∑ v : V, ∑ u ∈ G.neighborFinset v, G.degree u
          = ∑ v : V, ∑ u : V, if G.Adj v u then G.degree u else 0 := by
            apply Finset.sum_congr rfl; intro v _
            rw [← Finset.sum_filter]
            congr 1; ext u; simp [mem_neighborFinset]
        _ = ∑ u : V, ∑ v : V, if G.Adj v u then G.degree u else 0 := Finset.sum_comm
        _ = ∑ u : V, (G.degree u) ^ 2 := by
            apply Finset.sum_congr rfl; intro u _
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, sq]
            have : (Finset.univ.filter (fun v => G.Adj v u)).card = G.degree u := by
              rw [← card_neighborFinset_eq_degree]
              congr 1; ext v; simp [mem_neighborFinset, adj_comm]
            rw [this]
    rwa [h2] at h1
  have hcs := four_mul_sq_edges_le G
  have hne : (Finset.univ : Finset V).Nonempty := Finset.card_pos.mp (by simpa using hn_pos)
  obtain ⟨v, _, hv_min⟩ := Finset.exists_min_image Finset.univ (fun v => (monoEdges G (cv v)).card) hne
  have hv_bound : n * (monoEdges G (cv v)).card ≤ ∑ w : V, (monoEdges G (cv w)).card := by
    calc n * (monoEdges G (cv v)).card
        = ∑ _w : V, (monoEdges G (cv v)).card := by simp [n]
      _ ≤ ∑ w : V, (monoEdges G (cv w)).card :=
          Finset.sum_le_sum (fun w _ => hv_min w (Finset.mem_univ w))
  refine ⟨monoEdges G (cv v), ?_, deleteEdges_monoEdges_even_cycles G (cv v)⟩
  have hkey_nat : n * n * (monoEdges G (cv v)).card + 4 * m ^ 2 ≤ n * n * m := by
    have h1 : n * (n * (monoEdges G (cv v)).card) ≤ n * ∑ w : V, (monoEdges G (cv w)).card :=
      Nat.mul_le_mul_left n hv_bound
    have h2 : n * (∑ w : V, (monoEdges G (cv w)).card) + n * ∑ u : V, (G.degree u) ^ 2 = n * (n * m) := by
      rw [← mul_add, hsum_all]
    nlinarith
  have hkey_real : (n : ℝ) ^ 2 * ((monoEdges G (cv v)).card : ℝ) + 4 * (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * (m : ℝ) := by
    have : ((n * n * (monoEdges G (cv v)).card + 4 * m ^ 2 : ℕ) : ℝ) ≤ ((n * n * m : ℕ) : ℝ) :=
      Nat.cast_le.mpr hkey_nat
    push_cast at this
    linarith
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hquad : 0 ≤ (5 * (m : ℝ) - (n : ℝ) ^ 2) * (20 * (m : ℝ) - (n : ℝ) ^ 2) := by
    nlinarith
  nlinarith [sq_pos_of_pos hn_rpos]

end Theorem1Dense

section Theorem2And3

variable {V : Type} [Fintype V]

/-- Number of edges between `N(u)` and `N(v)`. -/
private def crossCount (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℕ :=
  ∑ x : V, ∑ y : V, if G.Adj u x ∧ G.Adj v y ∧ G.Adj x y then 1 else 0

/-- Number of common neighbors of `v` and `x`. -/
private def codeg (G : SimpleGraph V) [DecidableRel G.Adj] (v x : V) : ℕ :=
  ∑ u : V, if G.Adj u v ∧ G.Adj u x then 1 else 0

/-- 2-coloring fixing `N(u)` to `true`, `N(v)` to `false`, and using `f` on `V \ (N(u) ∪ N(v))`. -/
private def extColor (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (f : V → Bool) (x : V) : Bool :=
  if G.Adj u x then true else if G.Adj v x then false else f x

private lemma two_mul_card_filter_edgeFinset [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : V → V → Prop) [DecidableRel P] (hPsym : ∀ x y, P x y → P y x) :
    2 * (G.edgeFinset.filter (fun e => Sym2.lift ⟨fun x y => decide (P x y),
      fun x y => by simp only [decide_eq_decide]; exact ⟨hPsym x y, hPsym y x⟩⟩ e)).card =
      ∑ x : V, ∑ y : V, if G.Adj x y ∧ P x y then 1 else 0 := by
  let S : Finset (Sym2 V) := G.edgeFinset.filter (fun e => Sym2.lift ⟨fun x y => decide (P x y),
    fun x y => by simp only [decide_eq_decide]; exact ⟨hPsym x y, hPsym y x⟩⟩ e)
  have hmemS : ∀ x y, s(x, y) ∈ S ↔ G.Adj x y ∧ P x y := by
    intro x y; simp [S, mem_edgeFinset]
  let H : SimpleGraph V := G.deleteEdges ((G.edgeFinset \ S : Finset (Sym2 V)) : Set (Sym2 V))
  let _ : DecidableRel H.Adj := fun x y => by dsimp [H, deleteEdges_adj]; infer_instance
  have hH_adj : ∀ x y, H.Adj x y ↔ G.Adj x y ∧ P x y := by
    intro x y
    simp only [H, deleteEdges_adj, Finset.mem_coe, mem_sdiff, mem_edgeFinset, hmemS]
    tauto
  have hH_edge : H.edgeFinset = S := by
    ext e
    induction e using Sym2.ind with
    | _ x y => simp only [mem_edgeFinset, mem_edgeSet, hmemS, hH_adj]
  have hhand := H.sum_degrees_eq_twice_card_edges
  rw [hH_edge] at hhand
  rw [← hhand]
  apply Finset.sum_congr rfl
  intro x _
  rw [← card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, ← Finset.sum_filter]
  have : H.neighborFinset x = Finset.univ.filter (fun y => G.Adj x y ∧ P x y) := by
    ext y; simp [mem_neighborFinset, hH_adj]
  rw [this, Finset.sum_filter]

private lemma exists_extColor_monoEdges_le [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) {u v : V} (huv : G.Adj u v) :
    ∃ f : V → Bool, 2 * (monoEdges G (extColor G u v f)).card + crossCount G u v ≤ G.edgeFinset.card := by
  let Pcross : V → V → Prop := fun x y => (G.Adj u x ∧ G.Adj v y) ∨ (G.Adj u y ∧ G.Adj v x)
  have hPsym : ∀ x y, Pcross x y → Pcross y x := by
    intro x y h; rcases h with h | h; exact Or.inr h; exact Or.inl h
  let crossEdges : Finset (Sym2 V) := G.edgeFinset.filter (fun e => Sym2.lift ⟨fun x y => decide (Pcross x y),
    fun x y => by simp only [decide_eq_decide]; exact ⟨hPsym x y, hPsym y x⟩⟩ e)
  have hcross_card : crossEdges.card = crossCount G u v := by
    have h2 := two_mul_card_filter_edgeFinset G Pcross hPsym
    have hdisj : ∀ x y : V,
        (if G.Adj x y ∧ Pcross x y then (1 : ℕ) else 0) =
        (if G.Adj u x ∧ G.Adj v y ∧ G.Adj x y then 1 else 0) +
        (if G.Adj u y ∧ G.Adj v x ∧ G.Adj x y then 1 else 0) := by
      intro x y
      by_cases hxy : G.Adj x y
      · by_cases h1 : G.Adj u x ∧ G.Adj v y
        · have h2 : ¬ (G.Adj u y ∧ G.Adj v x) := by
            rintro ⟨huy, _⟩
            exact not_adj_of_cliqueFree_three hcf h1.1 huy hxy
          simp [Pcross, hxy, h1, h2]
        · by_cases h2 : G.Adj u y ∧ G.Adj v x
          · simp [Pcross, hxy, h1, h2]
          · simp [Pcross, hxy, h1, h2]
      · simp [hxy]
    have hsum_eq : (∑ x : V, ∑ y : V, if G.Adj x y ∧ Pcross x y then 1 else 0) = 2 * crossCount G u v := by
      simp_rw [hdisj, Finset.sum_add_distrib]
      have hswap : (∑ x : V, ∑ y : V, if G.Adj u y ∧ G.Adj v x ∧ G.Adj x y then 1 else 0) =
          crossCount G u v := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro x _
        apply Finset.sum_congr rfl; intro y _
        simp [adj_comm]
      rw [hswap]
      unfold crossCount
      omega
    change 2 * crossEdges.card = _ at h2
    omega
  have hper_edge : ∀ e ∈ G.edgeFinset,
      2 * (∑ f : V → Bool, if e ∈ monoEdges G (extColor G u v f) then 1 else 0) =
        if e ∈ crossEdges then 0 else Fintype.card (V → Bool) := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : G.Adj x y := (mem_edgeFinset.mp he)
      have hcross_mem : s(x, y) ∈ crossEdges ↔ Pcross x y := by
        simp [crossEdges, mem_edgeFinset, hxy]
      by_cases hc : s(x, y) ∈ crossEdges
      · rw [if_pos hc]
        have hpc : Pcross x y := hcross_mem.mp hc
        suffices h0 : ∀ f : V → Bool, s(x, y) ∉ monoEdges G (extColor G u v f) by
          simp [h0]
        intro f hf
        rw [mem_monoEdges_iff] at hf
        rcases hpc with ⟨hux, hvy⟩ | ⟨huy, hvx⟩
        · have h1 : extColor G u v f x = true := by simp [extColor, hux]
          have h2 : extColor G u v f y = false := by
            have hny : ¬ G.Adj u y := fun huy => not_adj_of_cliqueFree_three hcf huv huy hvy
            simp [extColor, hny, hvy]
          rw [h1, h2] at hf; exact Bool.noConfusion hf.2
        · have h1 : extColor G u v f y = true := by simp [extColor, huy]
          have h2 : extColor G u v f x = false := by
            have hnx : ¬ G.Adj u x := fun hux => not_adj_of_cliqueFree_three hcf huv hux hvx
            simp [extColor, hnx, hvx]
          rw [h1, h2] at hf; exact Bool.noConfusion hf.2
      · rw [if_neg hc]
        have hnpc : ¬ Pcross x y := fun h => hc (hcross_mem.mpr h)
        have hex_free : (¬ G.Adj u x ∧ ¬ G.Adj v x) ∨ (¬ G.Adj u y ∧ ¬ G.Adj v y) := by
          by_contra hall
          push Not at hall
          have hx_in : G.Adj u x ∨ G.Adj v x := by
            by_cases h : G.Adj u x; exact Or.inl h; exact Or.inr (hall.1 h)
          have hy_in : G.Adj u y ∨ G.Adj v y := by
            by_cases h : G.Adj u y; exact Or.inl h; exact Or.inr (hall.2 h)
          rcases hx_in with hux | hvx <;> rcases hy_in with huy | hvy
          · exact not_adj_of_cliqueFree_three hcf hux huy hxy
          · exact hnpc (Or.inl ⟨hux, hvy⟩)
          · exact hnpc (Or.inr ⟨huy, hvx⟩)
          · exact not_adj_of_cliqueFree_three hcf hvx hvy hxy
        have hinv_sum : ∀ w z : V, w ≠ z → ¬ G.Adj u w → ¬ G.Adj v w →
            2 * (∑ f : V → Bool, if extColor G u v f w = extColor G u v f z then 1 else 0) =
              Fintype.card (V → Bool) := by
          intro w z hwz hnuw hnvw
          let flip : (V → Bool) → (V → Bool) := fun f => Function.update f w (!f w)
          have hflip_inv : Function.Involutive flip := by
            intro f; funext t
            by_cases ht : t = w
            · subst ht; simp [flip]
            · simp [flip, ht]
          have hflip_bij : Function.Bijective flip := hflip_inv.bijective
          have hflip_eq : ∀ f : V → Bool,
              (if extColor G u v f w = extColor G u v f z then (1 : ℕ) else 0) +
              (if extColor G u v (flip f) w = extColor G u v (flip f) z then 1 else 0) = 1 := by
            intro f
            have hw1 : extColor G u v f w = f w := by simp [extColor, hnuw, hnvw]
            have hw2 : extColor G u v (flip f) w = !f w := by simp [extColor, hnuw, hnvw, flip]
            have hz : extColor G u v (flip f) z = extColor G u v f z := by
              simp [extColor, flip, hwz.symm]
            rw [hw1, hw2, hz]
            cases f w <;> cases extColor G u v f z <;> simp
          have hsum_flip : (∑ f : V → Bool, if extColor G u v (flip f) w = extColor G u v (flip f) z then 1 else 0) =
              ∑ f : V → Bool, if extColor G u v f w = extColor G u v f z then 1 else 0 :=
            Fintype.sum_bijective flip hflip_bij _ _ (fun _ => rfl)
          calc 2 * (∑ f : V → Bool, if extColor G u v f w = extColor G u v f z then 1 else 0)
              = (∑ f : V → Bool, if extColor G u v f w = extColor G u v f z then 1 else 0) +
                (∑ f : V → Bool, if extColor G u v (flip f) w = extColor G u v (flip f) z then 1 else 0) := by
                rw [hsum_flip]; omega
            _ = ∑ f : V → Bool, ((if extColor G u v f w = extColor G u v f z then 1 else 0) +
                (if extColor G u v (flip f) w = extColor G u v (flip f) z then 1 else 0)) :=
                (Finset.sum_add_distrib).symm
            _ = ∑ _f : V → Bool, 1 := Finset.sum_congr rfl (fun f _ => hflip_eq f)
            _ = Fintype.card (V → Bool) := by simp
        have hmem_simp : ∀ f : V → Bool,
            (s(x, y) ∈ monoEdges G (extColor G u v f)) ↔ extColor G u v f x = extColor G u v f y := by
          intro f; simp [mem_monoEdges_iff, hxy]
        simp_rw [hmem_simp]
        rcases hex_free with ⟨hnux, hnvx⟩ | ⟨hnuy, hnvy⟩
        · exact hinv_sum x y hxy.ne hnux hnvx
        · have := hinv_sum y x hxy.ne.symm hnuy hnvy
          simpa [eq_comm] using this
  have htot :
      2 * (∑ f : V → Bool, (monoEdges G (extColor G u v f)).card) +
        Fintype.card (V → Bool) * crossCount G u v =
      Fintype.card (V → Bool) * G.edgeFinset.card := by
    have hswap : ∑ f : V → Bool, (monoEdges G (extColor G u v f)).card =
        ∑ e ∈ G.edgeFinset, ∑ f : V → Bool, if e ∈ monoEdges G (extColor G u v f) then 1 else 0 := by
      calc ∑ f : V → Bool, (monoEdges G (extColor G u v f)).card
          = ∑ f : V → Bool, ∑ e ∈ G.edgeFinset, if e ∈ monoEdges G (extColor G u v f) then 1 else 0 := by
            apply Finset.sum_congr rfl; intro f _
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            congr 1; ext e
            simp only [mem_filter]
            exact ⟨fun h => ⟨monoEdges_subset_edgeFinset G _ h, h⟩, fun h => h.2⟩
        _ = ∑ e ∈ G.edgeFinset, ∑ f : V → Bool, if e ∈ monoEdges G (extColor G u v f) then 1 else 0 :=
            Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    have hsum_pe : ∑ e ∈ G.edgeFinset,
        2 * (∑ f : V → Bool, if e ∈ monoEdges G (extColor G u v f) then 1 else 0) =
        ∑ e ∈ G.edgeFinset, if e ∈ crossEdges then 0 else Fintype.card (V → Bool) :=
      Finset.sum_congr rfl hper_edge
    rw [hsum_pe]
    have hsplit : (∑ e ∈ G.edgeFinset, if e ∈ crossEdges then 0 else Fintype.card (V → Bool)) +
        (∑ e ∈ G.edgeFinset, if e ∈ crossEdges then Fintype.card (V → Bool) else 0) =
        G.edgeFinset.card * Fintype.card (V → Bool) := by
      rw [← Finset.sum_add_distrib]
      have : ∀ e ∈ G.edgeFinset,
          (if e ∈ crossEdges then 0 else Fintype.card (V → Bool)) +
          (if e ∈ crossEdges then Fintype.card (V → Bool) else 0) = Fintype.card (V → Bool) := by
        intro e _; split_ifs <;> omega
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
    have hcross_sum : (∑ e ∈ G.edgeFinset, if e ∈ crossEdges then Fintype.card (V → Bool) else 0) =
        crossEdges.card * Fintype.card (V → Bool) := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      congr 2; ext e
      simp only [mem_filter, and_iff_right_iff_imp]
      exact fun h => (Finset.filter_subset _ _) h
    rw [hcross_sum, hcross_card] at hsplit
    linarith
  have hne : (Finset.univ : Finset (V → Bool)).Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
  obtain ⟨f, _, hf_min⟩ := Finset.exists_min_image Finset.univ
    (fun f => (monoEdges G (extColor G u v f)).card) hne
  have hmin_le : Fintype.card (V → Bool) * (monoEdges G (extColor G u v f)).card ≤
      ∑ g : V → Bool, (monoEdges G (extColor G u v g)).card := by
    calc Fintype.card (V → Bool) * (monoEdges G (extColor G u v f)).card
        = ∑ _g : V → Bool, (monoEdges G (extColor G u v f)).card := by simp
      _ ≤ ∑ g : V → Bool, (monoEdges G (extColor G u v g)).card :=
          Finset.sum_le_sum (fun g _ => hf_min g (Finset.mem_univ g))
  have hcard_pos : 0 < Fintype.card (V → Bool) := Fintype.card_pos_iff.mpr ⟨fun _ => false⟩
  refine ⟨f, ?_⟩
  have hmul : Fintype.card (V → Bool) * (2 * (monoEdges G (extColor G u v f)).card + crossCount G u v) ≤
      Fintype.card (V → Bool) * G.edgeFinset.card := by
    nlinarith
  exact Nat.le_of_mul_le_mul_left hmul hcard_pos

private lemma sum_crossCount_eq_sum_sq_codeg (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ u : V, ∑ v : V, if G.Adj u v then crossCount G u v else 0) =
      ∑ v : V, ∑ x : V, (codeg G v x) ^ 2 := by
  have h1 : (∑ u : V, ∑ v : V, if G.Adj u v then crossCount G u v else 0) =
      ∑ u : V, ∑ v : V, ∑ x : V, ∑ y : V,
        (if G.Adj u v ∧ G.Adj u x then 1 else 0) * (if G.Adj v y ∧ G.Adj x y then 1 else 0) := by
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    by_cases huv : G.Adj u v
    · rw [if_pos huv]
      unfold crossCount
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      by_cases hux : G.Adj u x <;> by_cases hvy : G.Adj v y <;> by_cases hxy : G.Adj x y <;>
        simp [huv, hux, hvy, hxy]
    · rw [if_neg huv]
      symm
      apply Finset.sum_eq_zero; intro x _
      apply Finset.sum_eq_zero; intro y _
      simp [huv]
  rw [h1]
  have h2 : (∑ u : V, ∑ v : V, ∑ x : V, ∑ y : V,
        (if G.Adj u v ∧ G.Adj u x then 1 else 0) * (if G.Adj v y ∧ G.Adj x y then 1 else 0)) =
      ∑ v : V, ∑ x : V, ∑ u : V, ∑ y : V,
        (if G.Adj u v ∧ G.Adj u x then 1 else 0) * (if G.Adj v y ∧ G.Adj x y then 1 else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    rw [Finset.sum_comm]
  rw [h2]
  apply Finset.sum_congr rfl; intro v _
  apply Finset.sum_congr rfl; intro x _
  have hfac : (∑ u : V, ∑ y : V,
      (if G.Adj u v ∧ G.Adj u x then 1 else 0) * (if G.Adj v y ∧ G.Adj x y then 1 else 0)) =
      (∑ u : V, if G.Adj u v ∧ G.Adj u x then 1 else 0) *
      (∑ y : V, if G.Adj v y ∧ G.Adj x y then 1 else 0) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro u _
    rw [Finset.mul_sum]
  rw [hfac, sq]
  congr 1
  unfold codeg
  apply Finset.sum_congr rfl; intro y _
  simp [adj_comm]

/-- **Theorem 2 (Low-density `C₄` / `tr(A⁴)` case, `|E(G)| ≤ 43n²/500`)**:
    Strictly improves `R1.H1` (`2n²/25 = 40n²/500`) and matches the exact pre-flag-algebra
    lower density threshold (`d ≤ 0.172`). -/
private theorem sparse_c4_case [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3)
    (hsparse : (G.edgeSet.ncard : ℝ) ≤ 43 * (Fintype.card V : ℝ) ^ 2 / 500) :
    ∃ S : Finset (Sym2 V), (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 ∧
      ∀ (v : V) (c : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
        c.IsCycle → Even c.length := by
  set n := Fintype.card V
  set m := G.edgeFinset.card
  rw [edgeSet_ncard_eq_edgeFinset_card] at hsparse
  by_cases hm0 : m = 0
  · refine ⟨monoEdges G (fun _ => false), ?_, deleteEdges_monoEdges_even_cycles G _⟩
    have hle : (monoEdges G (fun _ => false)).card ≤ m :=
      Finset.card_le_card (monoEdges_subset_edgeFinset G _)
    have h0 : (monoEdges G (fun _ => false)).card = 0 := by omega
    rw [h0, Nat.cast_zero]
    positivity
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hn_pos : 0 < n := by
    by_contra h
    push Not at h
    have hn0 : n = 0 := by omega
    have _ : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
    have : G.edgeFinset = ∅ := Finset.eq_empty_of_isEmpty _
    exact hm0 (by simp [m, this])
  let U : Finset (V × V) := (Finset.univ ×ˢ Finset.univ).filter (fun p => ¬ G.Adj p.1 p.2)
  let Eord : Finset (V × V) := (Finset.univ ×ˢ Finset.univ).filter (fun p => G.Adj p.1 p.2)
  have hEord_card : Eord.card = 2 * m := by
    have hsum : Eord.card = ∑ u : V, G.degree u := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      apply Finset.sum_congr rfl; intro u _
      rw [← card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, ← Finset.sum_filter]
      congr 1; ext v; simp [mem_neighborFinset]
    rw [hsum, G.sum_degrees_eq_twice_card_edges]
  have hU_card : U.card + 2 * m = n ^ 2 := by
    have hadd : U.card + Eord.card = ((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V)).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h1 h2))]
      congr 1; ext p; simp; tauto
    rw [hEord_card, Finset.card_product, Finset.card_univ (α := V), ← sq] at hadd
    exact hadd
  have hcodeg_adj : ∀ v x : V, G.Adj v x → codeg G v x = 0 := by
    intro v x hvx
    unfold codeg
    apply Finset.sum_eq_zero; intro u _
    have hno : ¬ (G.Adj u v ∧ G.Adj u x) := fun ⟨huv, hux⟩ =>
      not_adj_of_cliqueFree_three hcf huv hux hvx
    simp [hno]
  have hsum_codeg_U : ∑ p ∈ U, codeg G p.1 p.2 = ∑ u : V, (G.degree u) ^ 2 := by
    have h1 : ∑ p ∈ U, codeg G p.1 p.2 = ∑ v : V, ∑ x : V, codeg G v x := by
      rw [← Finset.sum_product', Finset.sum_filter]
      apply Finset.sum_congr rfl; intro p _
      by_cases h : G.Adj p.1 p.2
      · simp [h, hcodeg_adj p.1 p.2 h]
      · simp [h]
    rw [h1]
    unfold codeg
    calc ∑ v : V, ∑ x : V, ∑ u : V, (if G.Adj u v ∧ G.Adj u x then 1 else 0)
        = ∑ u : V, ∑ v : V, ∑ x : V, (if G.Adj u v ∧ G.Adj u x then 1 else 0) := by
          trans ∑ v : V, ∑ u : V, ∑ x : V, (if G.Adj u v ∧ G.Adj u x then 1 else 0)
          · apply Finset.sum_congr rfl; intro v _; exact Finset.sum_comm
          · exact Finset.sum_comm
      _ = ∑ u : V, (G.degree u) ^ 2 := by
          apply Finset.sum_congr rfl; intro u _
          have hfac : ∑ v : V, ∑ x : V, (if G.Adj u v ∧ G.Adj u x then 1 else 0) =
              (∑ v : V, if G.Adj u v then 1 else 0) * (∑ x : V, if G.Adj u x then 1 else 0) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro v _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro x _
            by_cases h1 : G.Adj u v <;> by_cases h2 : G.Adj u x <;> simp [h1, h2]
          rw [hfac, sq]
          congr 1 <;> {
            rw [← card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, ← Finset.sum_filter]
            congr 1; ext v; simp [mem_neighborFinset]
          }
  have hsum_sq_codeg_U : ∑ p ∈ U, (codeg G p.1 p.2) ^ 2 = ∑ v : V, ∑ x : V, (codeg G v x) ^ 2 := by
    rw [← Finset.sum_product', Finset.sum_filter]
    apply Finset.sum_congr rfl; intro p _
    by_cases h : G.Adj p.1 p.2
    · simp [h, hcodeg_adj p.1 p.2 h]
    · simp [h]
  have hcsU := sq_sum_le_card_mul_sum_sq U (fun p => codeg G p.1 p.2)
  rw [hsum_codeg_U, hsum_sq_codeg_U, ← sum_crossCount_eq_sum_sq_codeg] at hcsU
  have hcsD := four_mul_sq_edges_le G
  have htrace_lb : 16 * m ^ 4 ≤ n ^ 2 * U.card * ∑ p ∈ Eord, crossCount G p.1 p.2 := by
    have hEord_sum : ∑ p ∈ Eord, crossCount G p.1 p.2 =
        ∑ u : V, ∑ v : V, if G.Adj u v then crossCount G u v else 0 := by
      rw [Finset.sum_filter, Finset.sum_product]
    rw [hEord_sum]
    have hsq : (4 * m ^ 2) ^ 2 ≤ (n * ∑ u : V, (G.degree u) ^ 2) ^ 2 :=
      Nat.pow_le_pow_left hcsD 2
    have h1 : (n * ∑ u : V, (G.degree u) ^ 2) ^ 2 = n ^ 2 * (∑ u : V, (G.degree u) ^ 2) ^ 2 := by ring
    have h2 : n ^ 2 * (∑ u : V, (G.degree u) ^ 2) ^ 2 ≤
        n ^ 2 * (U.card * ∑ u : V, ∑ v : V, if G.Adj u v then crossCount G u v else 0) :=
      Nat.mul_le_mul_left (n ^ 2) hcsU
    linarith [hsq, h1, h2]
  have hEord_ne : Eord.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, hp_mem, hp_max⟩ := Finset.exists_max_image Eord (fun q => crossCount G q.1 q.2) hEord_ne
  have hcross_max_sum : ∑ q ∈ Eord, crossCount G q.1 q.2 ≤ (2 * m) * crossCount G p.1 p.2 := by
    calc ∑ q ∈ Eord, crossCount G q.1 q.2
        ≤ ∑ _q ∈ Eord, crossCount G p.1 p.2 := Finset.sum_le_sum (fun q hq => hp_max q hq)
      _ = Eord.card * crossCount G p.1 p.2 := by simp
      _ = (2 * m) * crossCount G p.1 p.2 := by rw [hEord_card]
  have hcross_lb : 8 * m ^ 3 ≤ n ^ 2 * U.card * crossCount G p.1 p.2 := by
    have h1 : 16 * m ^ 4 ≤ n ^ 2 * U.card * ((2 * m) * crossCount G p.1 p.2) :=
      htrace_lb.trans (Nat.mul_le_mul_left _ hcross_max_sum)
    have h2 : (2 * m) * (8 * m ^ 3) ≤ (2 * m) * (n ^ 2 * U.card * crossCount G p.1 p.2) := by
      linarith
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  have hp_adj : G.Adj p.1 p.2 := (Finset.mem_filter.mp hp_mem).2
  obtain ⟨f, hf⟩ := exists_extColor_monoEdges_le G hcf hp_adj
  refine ⟨monoEdges G (extColor G p.1 p.2 f), ?_, deleteEdges_monoEdges_even_cycles G _⟩
  have hnat_bound : 2 * (n ^ 2 * U.card) * (monoEdges G (extColor G p.1 p.2 f)).card + 8 * m ^ 3 ≤
      n ^ 2 * U.card * m := by
    have h1 : n ^ 2 * U.card * (2 * (monoEdges G (extColor G p.1 p.2 f)).card + crossCount G p.1 p.2) ≤
        n ^ 2 * U.card * m := Nat.mul_le_mul_left _ hf
    linarith
  have hreal_bound :
      2 * (n : ℝ) ^ 2 * (U.card : ℝ) * ((monoEdges G (extColor G p.1 p.2 f)).card : ℝ) + 8 * (m : ℝ) ^ 3 ≤
        (n : ℝ) ^ 2 * (U.card : ℝ) * (m : ℝ) := by
    have : ((2 * (n ^ 2 * U.card) * (monoEdges G (extColor G p.1 p.2 f)).card + 8 * m ^ 3 : ℕ) : ℝ) ≤
        ((n ^ 2 * U.card * m : ℕ) : ℝ) := Nat.cast_le.mpr hnat_bound
    push_cast at this
    linarith
  have hU_real : (U.card : ℝ) = (n : ℝ) ^ 2 - 2 * (m : ℝ) := by
    have : ((U.card + 2 * m : ℕ) : ℝ) = ((n ^ 2 : ℕ) : ℝ) := congrArg Nat.cast hU_card
    push_cast at this
    linarith
  rw [hU_real] at hreal_bound
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hm_rnonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hU_rpos : (0 : ℝ) < (n : ℝ) ^ 2 - 2 * (m : ℝ) := by
    nlinarith [sq_pos_of_pos hn_rpos]
  have hcubic : 0 ≤ 200 * (m : ℝ) ^ 3 + 50 * (m : ℝ) ^ 2 * (n : ℝ) ^ 2 -
      29 * (m : ℝ) * (n : ℝ) ^ 4 + 2 * (n : ℝ) ^ 6 := by
    have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn_rpos
    set c : ℝ := (m : ℝ) / (n : ℝ) ^ 2
    have hc0 : 0 ≤ c := div_nonneg hm_rnonneg (le_of_lt hn2_pos)
    have hc1 : c ≤ 43 / 500 := by
      rw [div_le_iff₀ hn2_pos]; linarith
    have hm_eq : (m : ℝ) = c * (n : ℝ) ^ 2 := by
      rw [div_mul_cancel₀ _ (ne_of_gt hn2_pos)]
    rw [hm_eq]
    have hfac : 200 * (c * (n : ℝ) ^ 2) ^ 3 + 50 * (c * (n : ℝ) ^ 2) ^ 2 * (n : ℝ) ^ 2 -
        29 * (c * (n : ℝ) ^ 2) * (n : ℝ) ^ 4 + 2 * (n : ℝ) ^ 6 =
        ((n : ℝ) ^ 2) ^ 3 * (200 * c ^ 3 + 50 * c ^ 2 - 29 * c + 2) := by ring
    rw [hfac]
    have hpoly : 0 ≤ 200 * c ^ 3 + 50 * c ^ 2 - 29 * c + 2 := by
      nlinarith [mul_nonneg hc0 (sub_nonneg.mpr hc1),
        mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hc1)]
    exact mul_nonneg (pow_nonneg (le_of_lt hn2_pos) 3) hpoly
  have hdenom_pos : 0 < 2 * (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 2 * (m : ℝ)) := by
    have : 0 < (n : ℝ) ^ 2 := sq_pos_of_pos hn_rpos
    positivity
  nlinarith

/-- **Mantel's Theorem**: every triangle-free graph on `n` vertices has at most `n²/4` edges. -/
private theorem mantel [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 3) :
    4 * G.edgeFinset.card ≤ Fintype.card V ^ 2 := by
  set n := Fintype.card V
  set m := G.edgeFinset.card
  by_cases hm0 : m = 0
  · simp [hm0]
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hadj_deg : ∀ u v : V, G.Adj u v → G.degree u + G.degree v ≤ n := by
    intro u v huv
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    have hdisj : Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
      rw [Finset.disjoint_left]
      intro w hwu hwv
      rw [mem_neighborFinset] at hwu hwv
      exact not_adj_of_cliqueFree_three hcf huv hwu hwv
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  have hsum_deg_sq : 2 * ∑ u : V, (G.degree u) ^ 2 ≤ 2 * (n * m) := by
    have h1 : 2 * ∑ u : V, (G.degree u) ^ 2 =
        ∑ u : V, ∑ v ∈ G.neighborFinset u, (G.degree u + G.degree v) := by
      have ha : ∑ u : V, ∑ _v ∈ G.neighborFinset u, G.degree u = ∑ u : V, (G.degree u) ^ 2 := by
        apply Finset.sum_congr rfl; intro u _
        rw [Finset.sum_const, smul_eq_mul, card_neighborFinset_eq_degree, sq]
      have hb : ∑ u : V, ∑ v ∈ G.neighborFinset u, G.degree v = ∑ u : V, (G.degree u) ^ 2 := by
        calc ∑ u : V, ∑ v ∈ G.neighborFinset u, G.degree v
            = ∑ u : V, ∑ v : V, if G.Adj u v then G.degree v else 0 := by
              apply Finset.sum_congr rfl; intro u _
              rw [← Finset.sum_filter]; congr 1; ext v; simp [mem_neighborFinset]
          _ = ∑ v : V, ∑ u : V, if G.Adj u v then G.degree v else 0 := Finset.sum_comm
          _ = ∑ v : V, (G.degree v) ^ 2 := by
              apply Finset.sum_congr rfl; intro v _
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, sq]
              have : (Finset.univ.filter (fun u => G.Adj u v)).card = G.degree v := by
                rw [← card_neighborFinset_eq_degree]; congr 1; ext u; simp [mem_neighborFinset, adj_comm]
              rw [this]
      simp_rw [Finset.sum_add_distrib]
      linarith
    rw [h1]
    calc ∑ u : V, ∑ v ∈ G.neighborFinset u, (G.degree u + G.degree v)
        ≤ ∑ u : V, ∑ _v ∈ G.neighborFinset u, n := by
          apply Finset.sum_le_sum; intro u _
          apply Finset.sum_le_sum; intro v hv
          exact hadj_deg u v ((mem_neighborFinset G u v).mp hv)
      _ = ∑ u : V, G.degree u * n := by
          apply Finset.sum_congr rfl; intro u _
          rw [Finset.sum_const, smul_eq_mul, card_neighborFinset_eq_degree]
      _ = (∑ u : V, G.degree u) * n := (Finset.sum_mul _ _ _).symm
      _ = 2 * (n * m) := by rw [G.sum_degrees_eq_twice_card_edges]; ring
  have hcs := four_mul_sq_edges_le G
  have hle : 4 * m ^ 2 ≤ n * (n * m) := by
    have : ∑ u : V, (G.degree u) ^ 2 ≤ n * m := by omega
    calc 4 * m ^ 2 ≤ n * ∑ u : V, (G.degree u) ^ 2 := hcs
      _ ≤ n * (n * m) := Nat.mul_le_mul_left n this
  have hmul : m * (4 * m) ≤ m * n ^ 2 := by linarith
  exact Nat.le_of_mul_le_mul_left hmul hm_pos

/-- **Theorem 3 (Large independent set, `|I| ≥ 3n/5`)**:
    If `G` is triangle-free and contains an independent set of size at least `3n/5`,
    then deleting the edges inside `V \ I` suffices (`≤ n²/25` by Mantel's theorem). -/
private theorem large_indep_case [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (I : Finset V) (hI : G.IsIndepSet (I : Set V))
    (hcard : 3 * (Fintype.card V : ℝ) / 5 ≤ (I.card : ℝ)) :
    ∃ S : Finset (Sym2 V), (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 ∧
      ∀ (v : V) (c : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
        c.IsCycle → Even c.length := by
  let c : V → Bool := fun x => decide (x ∈ I)
  refine ⟨monoEdges G c, ?_, deleteEdges_monoEdges_even_cycles G c⟩
  let R := {x : V // x ∉ I}
  let H : SimpleGraph R := G.induce (Iᶜ : Set V)
  let _ : DecidableRel H.Adj := fun x y => by dsimp [H, induce]; infer_instance
  have hH_cf : H.CliqueFree 3 := by
    intro s hs
    have hmap : G.IsNClique 3 (s.map ⟨Subtype.val, Subtype.val_injective⟩) := by
      rw [isNClique_iff] at hs ⊢
      refine ⟨?_, by simp [hs.2]⟩
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk] at ha hb
      rcases ha with ⟨a', ha', rfl⟩
      rcases hb with ⟨b', hb', rfl⟩
      exact hs.1 ha' hb' (fun h => hab (congrArg Subtype.val h))
    exact hcf _ hmap
  have hmantel := mantel H hH_cf
  have hcard_eq : (monoEdges G c).card = H.edgeFinset.card := by
    have h2G := two_mul_card_monoEdges G c
    have h2H := H.sum_degrees_eq_twice_card_edges
    have hsum_eq : ∑ u : V, ((G.neighborFinset u).filter (fun v => c u = c v)).card =
        ∑ u : R, H.degree u := by
      have hI_zero : ∀ u ∈ I, ((G.neighborFinset u).filter (fun v => c u = c v)).card = 0 := by
        intro u hu
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v hv
        rw [mem_neighborFinset] at hv
        intro hcv
        have hvI : v ∈ I := by simpa [c, hu] using hcv.symm
        exact hI hu hvI hv.ne hv
      calc ∑ u : V, ((G.neighborFinset u).filter (fun v => c u = c v)).card
          = ∑ u ∈ Finset.univ.filter (fun x : V => x ∉ I),
              ((G.neighborFinset u).filter (fun v => c u = c v)).card := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl; intro u _
            by_cases hu : u ∈ I
            · simp [hu, hI_zero u hu]
            · simp [hu]
        _ = ∑ u : R, ((G.neighborFinset u.val).filter (fun v => c u.val = c v)).card :=
            Finset.sum_subtype (Finset.univ.filter (fun x : V => x ∉ I))
              (fun x => by simp) (fun u => ((G.neighborFinset u).filter (fun v => c u = c v)).card)
        _ = ∑ u : R, H.degree u := by
            apply Finset.sum_congr rfl; intro u _
            rw [← card_neighborFinset_eq_degree]
            refine Finset.card_bij (fun v hv => ⟨v, ?_⟩) ?_ ?_ ?_
            · simp only [mem_filter, c, decide_eq_false_iff_not.mpr u.property] at hv
              simpa [decide_eq_false_iff_not] using hv.2.symm
            · intro v hv
              simp only [mem_filter, mem_neighborFinset] at hv ⊢
              exact hv.1
            · intro v₁ _ v₂ _ h
              exact congrArg Subtype.val h
            · intro w hw
              refine ⟨w.val, ?_, Subtype.eta w _⟩
              simp only [mem_filter, mem_neighborFinset] at hw ⊢
              exact ⟨hw, by simp [c, u.property, w.property]⟩
    omega
  have hR_card : Fintype.card R + I.card = Fintype.card V := by
    have : Fintype.card R = (Finset.univ.filter (fun x : V => x ∉ I)).card := Fintype.card_subtype _
    rw [this]
    have hadd := Finset.card_union_of_disjoint
      (s := Finset.univ.filter (fun x : V => x ∉ I)) (t := I)
      (Finset.disjoint_left.mpr (fun x hx hI => (Finset.mem_filter.mp hx).2 hI))
    have hunion : Finset.univ.filter (fun x : V => x ∉ I) ∪ I = Finset.univ := by
      ext x; simp; tauto
    rw [hunion, Finset.card_univ] at hadd
    exact hadd.symm
  rw [hcard_eq]
  have hmantel_r : 4 * (H.edgeFinset.card : ℝ) ≤ (Fintype.card R : ℝ) ^ 2 := by
    exact_mod_cast hmantel
  have hR_r : (Fintype.card R : ℝ) = (Fintype.card V : ℝ) - (I.card : ℝ) := by
    have : ((Fintype.card R + I.card : ℕ) : ℝ) = (Fintype.card V : ℝ) := congrArg Nat.cast hR_card
    push_cast at this; linarith
  rw [hR_r] at hmantel_r
  have hI_le : (I.card : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast Finset.card_le_univ I
  nlinarith

/-- Corollary of Theorem 3: High maximum degree (`d(v) ≥ 3n/5`). -/
private theorem max_deg_case [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (v : V)
    (hdeg : 3 * (Fintype.card V : ℝ) / 5 ≤ (G.degree v : ℝ)) :
    ∃ S : Finset (Sym2 V), (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 ∧
      ∀ (u : V) (c : (G.deleteEdges (S : Set (Sym2 V))).Walk u u),
        c.IsCycle → Even c.length := by
  have hI : G.IsIndepSet ((G.neighborFinset v : Finset V) : Set V) := by
    intro a ha b hb _
    simp only [Finset.mem_coe, mem_neighborFinset] at ha hb
    exact not_adj_of_cliqueFree_three hcf ha hb
  apply large_indep_case G hcf (G.neighborFinset v) hI
  rwa [card_neighborFinset_eq_degree]

end Theorem2And3

section Theorem4And5

variable {V : Type}

/-- Subwalk of `p` from index `i` to index `j` (`i ≤ j ≤ p.length`), of length `j - i`. -/
private def subwalk {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (i j : ℕ) (hij : i ≤ j) :
    G.Walk (p.getVert i) (p.getVert j) :=
  ((p.drop i).take (j - i)).copy rfl (by rw [Walk.drop_getVert, Nat.add_sub_cancel' hij])

private lemma subwalk_length {G : SimpleGraph V} {u v : V} (p : G.Walk u v) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ p.length) :
    (subwalk p i j hij).length = j - i := by
  simp [subwalk]
  omega

private lemma min_odd_walk_getVert_inj {G : SimpleGraph V} {u : V} (w : G.Walk u u)
    (hodd : Odd w.length)
    (hmin : ∀ (x : V) (q : G.Walk x x), Odd q.length → w.length ≤ q.length)
    {i j : ℕ} (hi : i < j) (hj : j < w.length) :
    w.getVert i ≠ w.getVert j := by
  intro heq
  let q1 : G.Walk (w.getVert i) (w.getVert i) := (subwalk w i j (le_of_lt hi)).copy rfl heq.symm
  have hq1_len : q1.length = j - i := by
    simp [q1, subwalk_length w (le_of_lt hi) (le_of_lt hj)]
  let q2 : G.Walk u u := (w.take i).append ((w.drop j).copy heq.symm rfl)
  have hq2_len : q2.length = i + (w.length - j) := by
    simp [q2]
    omega
  have hsum : q1.length + q2.length = w.length := by omega
  have hq1_lt : q1.length < w.length := by omega
  have hq2_lt : q2.length < w.length := by omega
  rcases Nat.even_or_odd q1.length with h1 | h1
  · have h2 : Odd q2.length := by
      rcases hodd with ⟨k, hk⟩
      rcases h1 with ⟨a, ha⟩
      exact ⟨k - a, by omega⟩
    exact absurd (hmin u q2 h2) (not_le.mpr hq2_lt)
  · exact absurd (hmin (w.getVert i) q1 h1) (not_le.mpr hq1_lt)

private lemma min_odd_walk_isCycle {G : SimpleGraph V} {u : V} (w : G.Walk u u)
    (hodd : Odd w.length)
    (hmin : ∀ (x : V) (q : G.Walk x x), Odd q.length → w.length ≤ q.length) :
    w.IsCycle := by
  have hlen3 : 3 ≤ w.length := by
    rcases hodd with ⟨k, hk⟩
    by_cases hk0 : k = 0
    · exfalso
      have hlen1 : w.length = 1 := by omega
      have hadj : G.Adj (w.getVert 0) (w.getVert 1) := w.adj_getVert_succ (by omega)
      rw [Walk.getVert_zero, ← hlen1, Walk.getVert_length] at hadj
      exact G.ne_of_adj hadj rfl
    · omega
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, hlen3⟩
  cases w with
  | nil => simp at hlen3
  | cons h p =>
    simp only [Walk.getVert_cons_succ, Walk.tail_cons, Walk.isPath_copy]
    rw [Walk.isPath_def, List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    ext
    dsimp only
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this b hb a ha hab.symm (Ne.symm hne) (by omega)
    simp only [Walk.length_support] at ha hb
    have hpa : p.support[a] = (Walk.cons h p).getVert (a + 1) := by
      rw [Walk.getVert_cons_succ, Walk.support_getElem_eq_getVert]
    have hpb : p.support[b] = (Walk.cons h p).getVert (b + 1) := by
      rw [Walk.getVert_cons_succ, Walk.support_getElem_eq_getVert]
    have heq : (Walk.cons h p).getVert (a + 1) = (Walk.cons h p).getVert (b + 1) := by
      rw [← hpa, ← hpb]; exact hab
    have hlen_cons : (Walk.cons h p).length = p.length + 1 := rfl
    by_cases hblen : b = p.length
    · have h0 : (Walk.cons h p).getVert 0 = (Walk.cons h p).getVert (a + 1) := by
        rw [Walk.getVert_zero, heq, hblen, ← hlen_cons, Walk.getVert_length]
      exact min_odd_walk_getVert_inj (Walk.cons h p) hodd hmin
        (by omega : 0 < a + 1) (by omega : a + 1 < (Walk.cons h p).length) h0
    · exact min_odd_walk_getVert_inj (Walk.cons h p) hodd hmin
        (by omega : a + 1 < b + 1) (by omega : b + 1 < (Walk.cons h p).length) heq

private lemma exists_odd_cycle_of_odd_walk {G : SimpleGraph V} {u : V} (w : G.Walk u u)
    (hodd : Odd w.length) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ Odd c.length := by
  classical
  let P : ℕ → Prop := fun n => ∃ (x : V) (q : G.Walk x x), q.length = n ∧ Odd q.length
  have hex : ∃ n, P n := ⟨w.length, u, w, rfl, hodd⟩
  obtain ⟨v, c, hclen, hcodd⟩ := Nat.find_spec hex
  have hmin : ∀ (x : V) (q : G.Walk x x), Odd q.length → c.length ≤ q.length := by
    intro x q hq
    rw [hclen]
    exact Nat.find_min' hex ⟨x, q, rfl, hq⟩
  exact ⟨v, c, min_odd_walk_isCycle c hcodd hmin, hcodd⟩

/-- Every cycle has even length iff the graph is 2-colorable (bipartite). -/
private theorem odd_cycle_free_iff_colorable_two {G : SimpleGraph V} :
    (∀ (v : V) (c : G.Walk v v), c.IsCycle → Even c.length) ↔ G.Colorable 2 := by
  rw [SimpleGraph.two_colorable_iff_forall_loop_even]
  constructor
  · intro h u w
    by_contra hnot
    have hodd : Odd w.length := Nat.not_even_iff_odd.mp hnot
    obtain ⟨v, c, hcyc, hcodd⟩ := exists_odd_cycle_of_odd_walk w hodd
    exact Nat.not_even_iff_odd.mpr hcodd (h v c hcyc)
  · intro h v c _
    exact h v c

private lemma min_odd_walk_neighbor_le_two [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    {u : V} (c : G.Walk u u) (hodd : Odd c.length)
    (hmin : ∀ (x : V) (q : G.Walk x x), Odd q.length → c.length ≤ q.length) :
    5 ≤ c.length ∧
    ∀ x : V, ((Finset.univ : Finset (Fin c.length)).filter (fun i => G.Adj x (c.getVert i.val))).card ≤ 2 := by
  have hlen5 : 5 ≤ c.length := by
    have hcyc := min_odd_walk_isCycle c hodd hmin
    have h3 : 3 ≤ c.length := hcyc.three_le_length
    rcases hodd with ⟨k, hk⟩
    by_cases hk1 : k = 1
    · exfalso
      have hlen3 : c.length = 3 := by omega
      have h01 : G.Adj (c.getVert 0) (c.getVert 1) := c.adj_getVert_succ (by omega)
      have h12 : G.Adj (c.getVert 1) (c.getVert 2) := c.adj_getVert_succ (by omega)
      have h20 : G.Adj (c.getVert 2) (c.getVert 0) := by
        have := c.adj_getVert_succ (by omega : 2 < c.length)
        rw [show 2 + 1 = c.length by omega, Walk.getVert_length] at this
        simpa [Walk.getVert_zero] using this
      exact not_adj_of_cliqueFree_three hcf h01 h20.symm h12
    · omega
  refine ⟨hlen5, ?_⟩
  intro x
  set S : Finset (Fin c.length) := Finset.univ.filter (fun i => G.Adj x (c.getVert i.val))
  by_contra hgt
  push Not at hgt
  have h3 : 3 ≤ S.card := by omega
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  let i := S.min' hS_ne
  have hi_mem : i ∈ S := Finset.min'_mem S hS_ne
  have hS1_card : 2 ≤ (S.erase i).card := by
    rw [Finset.card_erase_of_mem hi_mem]; omega
  have hS1_ne : (S.erase i).Nonempty := Finset.card_pos.mp (by omega)
  let j := (S.erase i).min' hS1_ne
  have hj_mem1 : j ∈ S.erase i := Finset.min'_mem _ hS1_ne
  have hj_mem : j ∈ S := Finset.mem_of_mem_erase hj_mem1
  have hij : i < j := lt_of_le_of_ne (Finset.min'_le S j hj_mem) (Ne.symm (Finset.ne_of_mem_erase hj_mem1))
  have hS2_card : 1 ≤ ((S.erase i).erase j).card := by
    rw [Finset.card_erase_of_mem hj_mem1]; omega
  obtain ⟨k, hk_mem2⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase i).erase j).card)
  have hk_mem1 : k ∈ S.erase i := Finset.mem_of_mem_erase hk_mem2
  have hk_mem : k ∈ S := Finset.mem_of_mem_erase hk_mem1
  have hjk : j < k := lt_of_le_of_ne (Finset.min'_le _ k hk_mem1) (Ne.symm (Finset.ne_of_mem_erase hk_mem2))
  have hxi : G.Adj x (c.getVert i.val) := (Finset.mem_filter.mp hi_mem).2
  have hxj : G.Adj x (c.getVert j.val) := (Finset.mem_filter.mp hj_mem).2
  have hxk : G.Adj x (c.getVert k.val) := (Finset.mem_filter.mp hk_mem).2
  have hL1_ge2 : 2 ≤ j.val - i.val := by
    by_contra hlt
    have heq1 : j.val = i.val + 1 := by omega
    have hadj := c.adj_getVert_succ (by omega : i.val < c.length)
    rw [← heq1] at hadj
    exact not_adj_of_cliqueFree_three hcf hxi hxj hadj
  have hL2_ge2 : 2 ≤ k.val - j.val := by
    by_contra hlt
    have heq1 : k.val = j.val + 1 := by omega
    have hadj := c.adj_getVert_succ (by omega : j.val < c.length)
    rw [← heq1] at hadj
    exact not_adj_of_cliqueFree_three hcf hxj hxk hadj
  have hL3_ge2 : 2 ≤ c.length - k.val + i.val := by
    by_contra hlt
    have hk_last : k.val + 1 = c.length := by omega
    have hi_zero : i.val = 0 := by omega
    have hadj := c.adj_getVert_succ (by omega : k.val < c.length)
    rw [hk_last, Walk.getVert_length] at hadj
    have hxi' : G.Adj x u := by simpa [hi_zero, Walk.getVert_zero] using hxi
    exact not_adj_of_cliqueFree_three hcf hxk hxi' hadj
  let q1 : G.Walk (c.getVert i.val) (c.getVert j.val) := subwalk c i.val j.val (le_of_lt hij)
  let q2 : G.Walk (c.getVert j.val) (c.getVert k.val) := subwalk c j.val k.val (le_of_lt hjk)
  let q3 : G.Walk (c.getVert k.val) (c.getVert i.val) := (c.drop k.val).append (c.take i.val)
  have hq1_len : q1.length = j.val - i.val := subwalk_length c (le_of_lt hij) (le_of_lt j.isLt)
  have hq2_len : q2.length = k.val - j.val := subwalk_length c (le_of_lt hjk) (le_of_lt k.isLt)
  have hq3_len : q3.length = c.length - k.val + i.val := by
    simp [q3, le_of_lt i.isLt]
  have hsum : q1.length + q2.length + q3.length = c.length := by omega
  have hboom : ∀ {a b : V} (q : G.Walk a b), G.Adj x a → G.Adj x b →
      Odd q.length → q.length + 2 < c.length → False := by
    intro a b q hxa hxb hqodd hqlt
    let w' : G.Walk x x := Walk.cons hxa (q.concat hxb.symm)
    have hw'_len : w'.length = q.length + 2 := by simp [w']
    have hw'_odd : Odd w'.length := by
      rw [hw'_len]; rcases hqodd with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
    exact absurd (hmin x w' hw'_odd) (not_le.mpr (by omega))
  rcases Nat.even_or_odd q1.length with h1 | h1
  · rcases Nat.even_or_odd q2.length with h2 | h2
    · have h3odd : Odd q3.length := by
        rcases hodd with ⟨t, ht⟩; rcases h1 with ⟨a, ha⟩; rcases h2 with ⟨b, hb⟩
        exact ⟨t - a - b, by omega⟩
      exact hboom q3 hxk hxi h3odd (by omega)
    · exact hboom q2 hxj hxk h2 (by omega)
  · exact hboom q1 hxi hxj h1 (by omega)

/-- **Theorem 4 (Andrásfai–Erdős–Sós Theorem, 1974)**:
    Every triangle-free graph on `n` vertices with minimum degree `> 2n/5` is bipartite
    (has only even cycles). -/
private theorem andrasfai_erdos_sos [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3)
    (hdeg : ∀ v : V, 2 * (Fintype.card V : ℝ) / 5 < (G.degree v : ℝ)) :
    ∀ (v : V) (c : G.Walk v v), c.IsCycle → Even c.length := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨v0, c0, _, hodd0⟩ := hnot
  have hodd0' : Odd c0.length := Nat.not_even_iff_odd.mp hodd0
  let P : ℕ → Prop := fun n => ∃ (x : V) (q : G.Walk x x), q.length = n ∧ Odd q.length
  have hex : ∃ n, P n := ⟨c0.length, v0, c0, rfl, hodd0'⟩
  obtain ⟨u, c, hclen, hcodd⟩ := Nat.find_spec hex
  have hmin : ∀ (x : V) (q : G.Walk x x), Odd q.length → c.length ≤ q.length := by
    intro x q hq; rw [hclen]; exact Nat.find_min' hex ⟨x, q, rfl, hq⟩
  obtain ⟨hlen5, hnb_le2⟩ := min_odd_walk_neighbor_le_two hcf c hcodd hmin
  have hdouble : ∑ i : Fin c.length, G.degree (c.getVert i.val) =
      ∑ x : V, ((Finset.univ : Finset (Fin c.length)).filter (fun i => G.Adj x (c.getVert i.val))).card := by
    calc ∑ i : Fin c.length, G.degree (c.getVert i.val)
        = ∑ i : Fin c.length, ∑ x : V, if G.Adj x (c.getVert i.val) then 1 else 0 := by
          apply Finset.sum_congr rfl; intro i _
          rw [← card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, ← Finset.sum_filter]
          congr 1; ext x; simp [mem_neighborFinset, adj_comm]
      _ = ∑ x : V, ∑ i : Fin c.length, if G.Adj x (c.getVert i.val) then 1 else 0 := Finset.sum_comm
      _ = ∑ x : V, ((Finset.univ : Finset (Fin c.length)).filter (fun i => G.Adj x (c.getVert i.val))).card := by
          apply Finset.sum_congr rfl; intro x _
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hupper : ∑ i : Fin c.length, G.degree (c.getVert i.val) ≤ 2 * Fintype.card V := by
    rw [hdouble]
    calc ∑ x : V, ((Finset.univ : Finset (Fin c.length)).filter (fun i => G.Adj x (c.getVert i.val))).card
        ≤ ∑ _x : V, 2 := Finset.sum_le_sum (fun x _ => hnb_le2 x)
      _ = 2 * Fintype.card V := by simp [mul_comm]
  have hupper_r : (∑ i : Fin c.length, (G.degree (c.getVert i.val) : ℝ)) ≤ 2 * (Fintype.card V : ℝ) := by
    have : ((∑ i : Fin c.length, G.degree (c.getVert i.val) : ℕ) : ℝ) ≤ ((2 * Fintype.card V : ℕ) : ℝ) :=
      Nat.cast_le.mpr hupper
    push_cast at this
    exact this
  have hne : (Finset.univ : Finset (Fin c.length)).Nonempty :=
    Finset.card_pos.mp (by simp; omega)
  have hlower_r : (c.length : ℝ) * (2 * (Fintype.card V : ℝ) / 5) <
      ∑ i : Fin c.length, (G.degree (c.getVert i.val) : ℝ) := by
    calc (c.length : ℝ) * (2 * (Fintype.card V : ℝ) / 5)
        = ∑ _i : Fin c.length, (2 * (Fintype.card V : ℝ) / 5) := by simp
      _ < ∑ i : Fin c.length, (G.degree (c.getVert i.val) : ℝ) :=
          Finset.sum_lt_sum_of_nonempty hne (fun i _ => hdeg (c.getVert i.val))
  have hlen5_r : (5 : ℝ) ≤ (c.length : ℝ) := by exact_mod_cast hlen5
  have hn_nonneg : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- **Theorem 5 (Minimum-degree vertex reduction)**:
    If `G - v` admits an odd-cycle transversal of size `≤ (n - 1)²/25` and
    `d(v) ≤ (4n - 2)/25`, then `G` admits one of size `≤ n²/25`. -/
private theorem vertex_induction_step [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (hdeg : (G.degree v : ℝ) ≤ (4 * (Fintype.card V : ℝ) - 2) / 25)
    (hIH : ∃ S' : Finset (Sym2 {x : V // x ≠ v}),
      (S'.card : ℝ) ≤ (Fintype.card {x : V // x ≠ v} : ℝ) ^ 2 / 25 ∧
      ∀ (u : {x : V // x ≠ v})
        (c : ((G.induce {x : V | x ≠ v}).deleteEdges (S' : Set (Sym2 {x : V // x ≠ v}))).Walk u u),
        c.IsCycle → Even c.length) :
    ∃ S : Finset (Sym2 V), (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 ∧
      ∀ (u : V) (c : (G.deleteEdges (S : Set (Sym2 V))).Walk u u),
        c.IsCycle → Even c.length := by
  let V' := {x : V // x ≠ v}
  let H : SimpleGraph V' := G.induce {x : V | x ≠ v}
  let _ : DecidableRel H.Adj := fun x y => by dsimp [H, induce]; infer_instance
  obtain ⟨S', hS'_card, hS'_even⟩ := hIH
  have hH_col : (H.deleteEdges (S' : Set (Sym2 V'))).Colorable 2 :=
    odd_cycle_free_iff_colorable_two.mp hS'_even
  obtain ⟨col⟩ := hH_col
  let cH : V' → Bool := fun x => decide (col x = 0)
  have hmonoH_sub : monoEdges H cH ⊆ S' := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_monoEdges_iff] at he
      have hcoleq : col x = col y := by
        have hdec : decide (col x = 0) = decide (col y = 0) := he.2
        have hx : (col x).val < 2 := (col x).isLt
        have hy : (col y).val < 2 := (col y).isLt
        apply Fin.ext
        by_cases h0 : col x = 0
        · have h1 : col y = 0 := by simpa [h0] using hdec.symm
          rw [h0, h1]
        · have h1 : col y ≠ 0 := by simpa [h0] using hdec
          have hx1 : (col x).val = 1 := by
            have : (col x).val ≠ 0 := fun hz => h0 (Fin.ext hz)
            omega
          have hy1 : (col y).val = 1 := by
            have : (col y).val ≠ 0 := fun hz => h1 (Fin.ext hz)
            omega
          omega
      by_contra hnotS
      exact col.valid (by simp [deleteEdges_adj, he.1, hnotS]) hcoleq
  have hmonoH_le : (monoEdges H cH).card ≤ S'.card := Finset.card_le_card hmonoH_sub
  let ext : Bool → V → Bool := fun b x => if h : x = v then b else cH ⟨x, h⟩
  -- Compute 2 * (monoEdges G (ext true)).card + 2 * (monoEdges G (ext false)).card
  have hsum_ext :
      2 * (monoEdges G (ext true)).card + 2 * (monoEdges G (ext false)).card =
        4 * (monoEdges H cH).card + 2 * G.degree v := by
    rw [two_mul_card_monoEdges, two_mul_card_monoEdges, ← Finset.sum_add_distrib]
    have hsplit_u : ∀ u : V,
        ((G.neighborFinset u).filter (fun w => ext true u = ext true w)).card +
        ((G.neighborFinset u).filter (fun w => ext false u = ext false w)).card =
          if hu : u = v then G.degree v
          else 2 * ((H.neighborFinset ⟨u, hu⟩).filter (fun y => cH ⟨u, hu⟩ = cH y)).card +
            (if G.Adj v u then 1 else 0) := by
      intro u
      by_cases hu : u = v
      · subst hu
        rw [dif_pos rfl]
        have hdisj : Disjoint ((G.neighborFinset u).filter (fun w => ext true u = ext true w))
            ((G.neighborFinset u).filter (fun w => ext false u = ext false w)) := by
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          simp only [mem_filter, mem_neighborFinset] at hw1 hw2
          have hwu : w ≠ u := hw1.1.ne.symm
          have h1 : true = cH ⟨w, hwu⟩ := by simpa [ext, hwu] using hw1.2
          have h2 : false = cH ⟨w, hwu⟩ := by simpa [ext, hwu] using hw2.2
          rw [← h1] at h2; exact Bool.noConfusion h2
        rw [← Finset.card_union_of_disjoint hdisj, ← card_neighborFinset_eq_degree]
        congr 1; ext w
        simp only [mem_union, mem_filter, mem_neighborFinset]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          have hwu : w ≠ u := h.ne.symm
          cases hc : cH ⟨w, hwu⟩
          · exact Or.inr ⟨h, by simp [ext, hwu, hc]⟩
          · exact Or.inl ⟨h, by simp [ext, hwu, hc]⟩
      · rw [dif_neg hu]
        -- For u ≠ v, split neighborFinset u into {w ≠ v} and {w = v}
        have hforb : ∀ b : Bool,
            ((G.neighborFinset u).filter (fun w => ext b u = ext b w)).card =
              ((H.neighborFinset ⟨u, hu⟩).filter (fun y => cH ⟨u, hu⟩ = cH y)).card +
              (if G.Adj v u ∧ cH ⟨u, hu⟩ = b then 1 else 0) := by
          intro b
          have hpart : ((G.neighborFinset u).filter (fun w => ext b u = ext b w)) =
              ((G.neighborFinset u).filter (fun w => ext b u = ext b w ∧ w ≠ v)) ∪
              ((G.neighborFinset u).filter (fun w => ext b u = ext b w ∧ w = v)) := by
            ext w; simp; tauto
          have hdisj : Disjoint
              ((G.neighborFinset u).filter (fun w => ext b u = ext b w ∧ w ≠ v))
              ((G.neighborFinset u).filter (fun w => ext b u = ext b w ∧ w = v)) := by
            rw [Finset.disjoint_left]; intro w h1 h2
            exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
          rw [hpart, Finset.card_union_of_disjoint hdisj]
          congr 1
          · refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).2.2⟩) ?_ ?_ ?_
            · intro w hw
              simp only [mem_filter, mem_neighborFinset] at hw ⊢
              exact ⟨hw.1, by simpa [ext, hu, hw.2.2] using hw.2.1⟩
            · intro w₁ _ w₂ _ h; exact congrArg Subtype.val h
            · intro y hy
              refine ⟨y.val, ?_, Subtype.eta y _⟩
              simp only [mem_filter, mem_neighborFinset] at hy ⊢
              exact ⟨hy.1, by simp [ext, hu, y.property, hy.2], y.property⟩
          · by_cases hcond : G.Adj v u ∧ cH ⟨u, hu⟩ = b
            · rw [if_pos hcond]
              have hsing : ((G.neighborFinset u).filter (fun w => ext b u = ext b w ∧ w = v)) = {v} := by
                ext w
                simp only [mem_filter, mem_neighborFinset, mem_singleton]
                constructor
                · intro h; exact h.2.2
                · rintro rfl; exact ⟨hcond.1.symm, by simp [ext, hu, hcond.2], rfl⟩
              rw [hsing, Finset.card_singleton]
            · rw [if_neg hcond, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro w hw
              simp only [mem_neighborFinset] at hw
              rintro ⟨heq, rfl⟩
              exact hcond ⟨hw.symm, by simpa [ext, hu] using heq⟩
        rw [hforb true, hforb false]
        by_cases hadj : G.Adj v u <;> cases cH ⟨u, hu⟩ <;> simp [hadj] <;> omega
    have hsum_rewrite :
        ∑ u : V, (((G.neighborFinset u).filter (fun w => ext true u = ext true w)).card +
          ((G.neighborFinset u).filter (fun w => ext false u = ext false w)).card) =
        G.degree v +
          ∑ x : V', (2 * ((H.neighborFinset x).filter (fun y => cH x = cH y)).card +
            (if G.Adj v x.val then 1 else 0)) := by
      rw [Finset.sum_congr rfl (fun u _ => hsplit_u u)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
      rw [dif_pos rfl]
      congr 1
      have herase : Finset.univ.erase v = Finset.univ.filter (fun x : V => x ≠ v) := by
        ext x; simp
      rw [herase]
      calc ∑ x ∈ Finset.univ.filter (fun x : V => x ≠ v),
              (if hu : x = v then G.degree v
               else 2 * ((H.neighborFinset ⟨x, hu⟩).filter (fun y => cH ⟨x, hu⟩ = cH y)).card +
                 (if G.Adj v x then 1 else 0))
          = ∑ x : V',
              (if hu : x.val = v then G.degree v
               else 2 * ((H.neighborFinset ⟨x.val, hu⟩).filter (fun y => cH ⟨x.val, hu⟩ = cH y)).card +
                 (if G.Adj v x.val then 1 else 0)) :=
            Finset.sum_subtype (Finset.univ.filter (fun x : V => x ≠ v)) (fun x => by simp) _
        _ = ∑ x : V', (2 * ((H.neighborFinset x).filter (fun y => cH x = cH y)).card +
              (if G.Adj v x.val then 1 else 0)) := by
            apply Finset.sum_congr rfl; intro x _
            rw [dif_neg x.property]
    rw [hsum_rewrite, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hH2 := two_mul_card_monoEdges H cH
    have hdeg_v : ∑ x : V', (if G.Adj v x.val then 1 else 0) = G.degree v := by
      rw [← Finset.sum_subtype (Finset.univ.filter (fun x : V => x ≠ v)) (fun x => by simp)
        (fun x => if G.Adj v x then 1 else 0)]
      rw [← card_neighborFinset_eq_degree, Finset.card_eq_sum_ones]
      have hnf : G.neighborFinset v = Finset.univ.filter (fun x : V => G.Adj v x) := by
        ext x; simp [mem_neighborFinset]
      rw [hnf, Finset.sum_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro x _
      by_cases hxv : x = v
      · subst hxv; simp
      · simp [hxv]
    omega
  -- Pick the better of ext true and ext false
  have hcard_V' : Fintype.card V' + 1 = Fintype.card V := by
    have : Fintype.card V' = (Finset.univ.filter (fun x : V => x ≠ v)).card := Fintype.card_subtype _
    rw [this]
    have herase : Finset.univ.filter (fun x : V => x ≠ v) = Finset.univ.erase v := by ext x; simp
    rw [herase, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    omega
  have hV'_real : (Fintype.card V' : ℝ) = (Fintype.card V : ℝ) - 1 := by
    have : ((Fintype.card V' + 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) := congrArg Nat.cast hcard_V'
    push_cast at this; linarith
  by_cases hle : (monoEdges G (ext true)).card ≤ (monoEdges G (ext false)).card
  · refine ⟨monoEdges G (ext true), ?_, deleteEdges_monoEdges_even_cycles G (ext true)⟩
    have h2 : 2 * (monoEdges G (ext true)).card ≤ 2 * S'.card + G.degree v := by omega
    have h2r : 2 * ((monoEdges G (ext true)).card : ℝ) ≤ 2 * (S'.card : ℝ) + (G.degree v : ℝ) := by
      exact_mod_cast h2
    rw [hV'_real] at hS'_card
    linarith
  · refine ⟨monoEdges G (ext false), ?_, deleteEdges_monoEdges_even_cycles G (ext false)⟩
    have h2 : 2 * (monoEdges G (ext false)).card ≤ 2 * S'.card + G.degree v := by omega
    have h2r : 2 * ((monoEdges G (ext false)).card : ℝ) ≤ 2 * (S'.card : ℝ) + (G.degree v : ℝ) := by
      exact_mod_cast h2
    rw [hV'_real] at hS'_card
    linarith

end Theorem4And5

section MainReduction

/-- **Main Reduction Theorem (for the full conjecture)**:
    Proving `H_narrow` implies the full Erdős `n²/25` conjecture for all finite triangle-free graphs. -/
private theorem H_narrow_implies_main :
    H_narrow → type_of% @OMA.S_opg_odd_cycle_transversal_in_triangle_free_graphs.main := by
  intro h_narrow
  -- Strong induction on n = Fintype.card V
  suffices hind : ∀ n : ℕ, ∀ (V : Type) [Fintype V], Fintype.card V = n →
      ∀ (G : SimpleGraph V), G.CliqueFree 3 →
        ∃ S : Finset (Sym2 V), (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 ∧
          ∀ (v : V) (c : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
            c.IsCycle → Even c.length by
    intro V _ G hcf
    exact hind (Fintype.card V) V rfl G hcf
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ hcard G hcf
    classical
    -- Case 1: |E(G)| ≤ 43n²/500 (Theorem 2: sparse C₄ / tr(A⁴) bound)
    by_cases hsparse : (G.edgeSet.ncard : ℝ) ≤ 43 * (Fintype.card V : ℝ) ^ 2 / 500
    · exact sparse_c4_case G hcf hsparse
    -- Case 2: |E(G)| ≥ n²/5 (Theorem 1: dense neighborhood-averaging bound)
    by_cases hdense : (Fintype.card V : ℝ) ^ 2 / 5 ≤ (G.edgeSet.ncard : ℝ)
    · exact dense_case G hcf hdense
    -- Case 3: large independent set |I| ≥ 3n/5 (Theorem 3: Mantel on V \ I)
    by_cases hindep : ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧
        3 * (Fintype.card V : ℝ) / 5 ≤ (I.card : ℝ)
    · obtain ⟨I, hI, hIcard⟩ := hindep
      exact large_indep_case G hcf I hI hIcard
    -- Case 4: minimum degree > 2n/5 (Theorem 4: Andrásfai–Erdős–Sós)
    by_cases haes : ∀ v : V, 2 * (Fintype.card V : ℝ) / 5 < (G.degree v : ℝ)
    · refine ⟨∅, by simp; positivity, ?_⟩
      obtain ⟨col⟩ := odd_cycle_free_iff_colorable_two.mp (andrasfai_erdos_sos G hcf haes)
      exact odd_cycle_free_iff_colorable_two.mpr ⟨col.comp (SimpleGraph.Hom.ofLE (G.deleteEdges_le _))⟩
    -- Case 5: minimum degree ≤ (4n - 2)/25 (Theorem 5: vertex induction)
    by_cases hlowdeg : ∃ v : V, (G.degree v : ℝ) ≤ (4 * (Fintype.card V : ℝ) - 2) / 25
    · obtain ⟨v, hv_deg⟩ := hlowdeg
      apply vertex_induction_step G v hv_deg
      have hV'_card : Fintype.card {x : V // x ≠ v} < n := by
        have hsub : Fintype.card {x : V // x ≠ v} = (Finset.univ.erase v).card := by
          rw [Fintype.card_subtype]
          congr 1; ext x; simp
        rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
        have hpos : 0 < n := by
          rw [← hcard]; exact Fintype.card_pos_iff.mpr ⟨v⟩
        omega
      have hH_cf : (G.induce {x : V | x ≠ v}).CliqueFree 3 := by
        intro s hs
        have hmap : G.IsNClique 3 (s.map ⟨Subtype.val, Subtype.val_injective⟩) := by
          rw [isNClique_iff] at hs ⊢
          refine ⟨?_, by simp [hs.2]⟩
          intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk] at ha hb
          rcases ha with ⟨a', ha', rfl⟩
          rcases hb with ⟨b', hb', rfl⟩
          exact hs.1 ha' hb' (fun h => hab (congrArg Subtype.val h))
        exact hcf _ hmap
      exact ih _ hV'_card {x : V // x ≠ v} rfl (G.induce {x : V | x ≠ v}) hH_cf
    -- Remaining case: all five conditions of H_narrow hold!
    push Not at hsparse hdense hindep haes hlowdeg
    have hdeg_ncard : ∀ v : V, (G.neighborSet v).ncard = G.degree v := by
      intro v
      rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset (G.neighborFinset v),
        coe_neighborFinset]
    simp_rw [← hdeg_ncard] at haes hlowdeg
    exact h_narrow V G hcf hsparse hdense hindep haes hlowdeg

/-- **Corollary (Reduction of `R1.H2`)**:
    Proving `H_narrow` closes `OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1.H2`. -/
private theorem H_narrow_implies_H2 :
    H_narrow → OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1.H2 := by
  intro h V _ G hcf _
  exact H_narrow_implies_main h V G hcf

end MainReduction

/-- Low-mid density band (`0.086 n² < |E(G)| ≤ 0.13 n²`) of `H_narrow`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.CliqueFree 3 →
    43 * (Fintype.card V : ℝ) ^ 2 / 500 < (G.edgeSet.ncard : ℝ) →
    (G.edgeSet.ncard : ℝ) ≤ 13 * (Fintype.card V : ℝ) ^ 2 / 100 →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) → (I.card : ℝ) < 3 * (Fintype.card V : ℝ) / 5) →
    (∃ v : V, ((G.neighborSet v).ncard : ℝ) ≤ 2 * (Fintype.card V : ℝ) / 5) →
    (∀ v : V, (4 * (Fintype.card V : ℝ) - 2) / 25 < ((G.neighborSet v).ncard : ℝ)) →
    ∃ S : Finset (Sym2 V), (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 ∧
      ∀ (v : V) (c : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
        c.IsCycle → Even c.length

/-- High-mid density band (`0.13 n² < |E(G)| < 0.20 n²`) of `H_narrow`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.CliqueFree 3 →
    13 * (Fintype.card V : ℝ) ^ 2 / 100 < (G.edgeSet.ncard : ℝ) →
    (G.edgeSet.ncard : ℝ) < (Fintype.card V : ℝ) ^ 2 / 5 →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) → (I.card : ℝ) < 3 * (Fintype.card V : ℝ) / 5) →
    (∃ v : V, ((G.neighborSet v).ncard : ℝ) ≤ 2 * (Fintype.card V : ℝ) / 5) →
    (∀ v : V, (4 * (Fintype.card V : ℝ) - 2) / 25 < ((G.neighborSet v).ncard : ℝ)) →
    ∃ S : Finset (Sym2 V), (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 ∧
      ∀ (v : V) (c : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
        c.IsCycle → Even c.length

theorem main : H1 → H2 → OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1.H2 := by
  intro h1 h2
  apply H_narrow_implies_H2
  intro V _ G hcf hlow hhigh hindep haes hlowdeg
  by_cases hmid : (G.edgeSet.ncard : ℝ) ≤ 13 * (Fintype.card V : ℝ) ^ 2 / 100
  · exact h1 V G hcf hlow hmid hindep haes hlowdeg
  · push Not at hmid
    exact h2 V G hcf hmid hhigh hindep haes hlowdeg

end OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1_H2_R1
