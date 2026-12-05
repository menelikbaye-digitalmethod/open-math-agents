import OMAReductions.R_Erdos713_erdos_713_parts_i_R2
import Mathlib

/-!
Erdős–Simonovits Extremal Asymptotics for Connected Cyclic Bipartite Graphs
(`OMA.R_Erdos713_erdos_713_parts_i_R2.H1`):
small-order vacuity, sub-unicyclic edge vacuity, Mantel bipartite upper bound, and unicyclic vs multicyclic split.

-- Credit: @mucoucah

Proves `OMA.R_Erdos713_erdos_713_parts_i_R2.H1` unconditionally across three vacuous regimes:
1. all vertex counts `q ≤ 3` (any cycle has length `≥ 3` and `≤ q`, forcing a `3`-cycle contradicting `G.IsBipartite`),
2. all sub-unicyclic edge counts `|E(G)| < q` (any connected graph on `Fin q` has `|E(G)| + 1 ≥ q`, with equality
   iff `G.IsTree`, contradicting `¬ G.IsAcyclic`), and
3. all super-Mantel edge counts `q ^ 2 < 4 * |E(G)|` (every bipartite graph on `q` vertices satisfies
   `4 * |E(G)| ≤ q ^ 2`),
and splits remaining `4 ≤ q`, `q ≤ |E(G)|`, `4 * |E(G)| ≤ q ^ 2` connected cyclic bipartite graphs into
unicyclic graphs (`H1`, `G.edgeFinset.card = q`, including `C_4` as the unique `q = 4` case) and multicyclic
graphs (`H2`, `5 ≤ q`, `q + 1 ≤ G.edgeFinset.card`, `4 * G.edgeFinset.card ≤ q ^ 2`).
-/

namespace OMA.R_Erdos713_erdos_713_parts_i_R2_H1_R1

open Filter SimpleGraph Finset
open scoped Topology Sym2

private lemma walk_coloring_parity {q : ℕ} {G : SimpleGraph (Fin q)}
    (col : G.Coloring (Fin 2)) {x y : Fin q} (p : G.Walk x y) :
    ((col x).val + p.length) % 2 = (col y).val := by
  have hmod0 : ∀ a : Fin q, ((col a).val + 0) % 2 = (col a).val := by
    intro a
    have ha : (col a).val < 2 := (col a).isLt
    omega
  have hstep : ∀ {a b : Fin q}, G.Adj a b → (col a).val + (col b).val = 1 := by
    intro a b hadj
    have hne : (col a).val ≠ (col b).val := fun h => col.valid hadj (Fin.ext h)
    have ha : (col a).val < 2 := (col a).isLt
    have hb : (col b).val < 2 := (col b).isLt
    omega
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.length_nil]
    exact hmod0 _
  | cons hadj p' ih =>
    have hs := hstep hadj
    simp only [SimpleGraph.Walk.length_cons]
    omega

private lemma small_order_vacuous {q : ℕ} (hq : q ≤ 3) {G : SimpleGraph (Fin q)}
    (hbip : G.IsBipartite) (hnot_acyc : ¬ G.IsAcyclic) : False := by
  classical
  obtain ⟨col⟩ := hbip
  have hnot : ¬ ∀ (v : Fin q) (c : G.Walk v v), ¬ c.IsCycle := hnot_acyc
  obtain ⟨v, hexc⟩ := not_forall.mp hnot
  obtain ⟨w, hnot_not⟩ := not_forall.mp hexc
  have hw : w.IsCycle := Classical.not_not.mp hnot_not
  have hge3 : 3 ≤ w.length := hw.three_le_length
  have hnodup_card : w.support.tail.toFinset.card = w.support.tail.length :=
    List.toFinset_card_of_nodup hw.support_nodup
  have hle_univ : w.support.tail.toFinset.card ≤ q := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ w.support.tail.toFinset
  have htail_len : w.support.tail.length = w.length := by
    rw [List.length_tail, w.length_support]
    omega
  have hlen3 : w.length = 3 := by omega
  have hpar := walk_coloring_parity col w
  have hv2 : (col v).val < 2 := (col v).isLt
  omega

private lemma lt_order_edges_vacuous {q : ℕ} {G : SimpleGraph (Fin q)}
    (hconn : G.Connected) (hnot_acyc : ¬ G.IsAcyclic)
    (hlt : Nat.card G.edgeSet < q) : False := by
  have hncard_v : Nat.card (Fin q) = q := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  have hge := hconn.card_vert_le_card_edgeSet_add_one
  rw [hncard_v] at hge
  have heq : Nat.card G.edgeSet + 1 = Nat.card (Fin q) := by
    rw [hncard_v]
    omega
  have htree : G.IsTree := G.isTree_iff_connected_and_card.mpr ⟨hconn, heq⟩
  exact hnot_acyc htree.isAcyclic

private lemma bipartite_mantel_bound {q : ℕ} {G : SimpleGraph (Fin q)}
    (hbip : G.IsBipartite) : 4 * Nat.card G.edgeSet ≤ q ^ 2 := by
  classical
  obtain ⟨col⟩ := hbip
  let A : Finset (Fin q) := Finset.univ.filter (fun v => col v = 0)
  let B : Finset (Fin q) := Finset.univ.filter (fun v => col v ≠ 0)
  have hdisj : Disjoint A B :=
    Finset.disjoint_filter.mpr (fun _ _ h0 hne0 => hne0 h0)
  have hunion : A ∪ B = Finset.univ := by
    ext v
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ => trivial, fun _ => em (col v = 0)⟩
  have hcard_sum : A.card + B.card = q := by
    have hu := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hu
    omega
  have hdegA : ∀ u ∈ A, G.degree u ≤ B.card := by
    intro u hu
    have hu0 : col u = 0 := (Finset.mem_filter.mp hu).2
    rw [← G.card_neighborFinset_eq_degree]
    refine Finset.card_le_card (fun w hw => ?_)
    have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp hw
    have hne : col u ≠ col w := col.valid hadj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, fun hw0 => hne (hu0.trans hw0.symm)⟩
  have hdegB : ∀ v ∈ B, G.degree v ≤ A.card := by
    intro v hv
    have hv_ne0 : col v ≠ 0 := (Finset.mem_filter.mp hv).2
    have hv1 : col v = 1 := Fin.eq_one_of_ne_zero (col v) hv_ne0
    rw [← G.card_neighborFinset_eq_degree]
    refine Finset.card_le_card (fun w hw => ?_)
    have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
    have hne : col v ≠ col w := col.valid hadj
    have hw_ne1 : col w ≠ 1 := fun hw1 => hne (hv1.trans hw1.symm)
    have hw0 : col w = 0 := by
      have hw_lt : (col w).val < 2 := (col w).isLt
      have hw_val_ne1 : (col w).val ≠ 1 := fun h => hw_ne1 (Fin.ext h)
      exact Fin.ext (by omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw0⟩
  have hhandshake : ∑ v : Fin q, G.degree v = 2 * G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  have hsum_split : ∑ v : Fin q, G.degree v = (∑ u ∈ A, G.degree u) + (∑ v ∈ B, G.degree v) := by
    rw [← hunion, Finset.sum_union hdisj]
  have hsumA : ∑ u ∈ A, G.degree u ≤ A.card * B.card := by
    calc
      ∑ u ∈ A, G.degree u ≤ ∑ _ ∈ A, B.card := Finset.sum_le_sum hdegA
      _ = A.card * B.card := by rw [Finset.sum_const, smul_eq_mul]
  have hsumB : ∑ v ∈ B, G.degree v ≤ B.card * A.card := by
    calc
      ∑ v ∈ B, G.degree v ≤ ∑ _ ∈ B, A.card := Finset.sum_le_sum hdegB
      _ = B.card * A.card := by rw [Finset.sum_const, smul_eq_mul]
  have he_le_ab : G.edgeFinset.card ≤ A.card * B.card := by
    have hmul_comm : B.card * A.card = A.card * B.card := Nat.mul_comm B.card A.card
    omega
  have hncard_e : Nat.card G.edgeSet = G.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, ← G.edgeFinset_card]
  have hamgm_int :
      (4 : ℤ) * ((A.card : ℤ) * (B.card : ℤ)) ≤ ((A.card : ℤ) + (B.card : ℤ)) ^ 2 := by
    nlinarith [sq_nonneg ((A.card : ℤ) - (B.card : ℤ))]
  have hamgm : 4 * (A.card * B.card) ≤ (A.card + B.card) ^ 2 := by exact_mod_cast hamgm_int
  rw [hcard_sum] at hamgm
  omega

/-- Power-law extremal limit for unicyclic connected bipartite graphs (`4 ≤ q`, `G.edgeFinset.card = q`). -/
def H1 : Prop :=
  ∀ (q : ℕ) (G : SimpleGraph (Fin q)) [Fintype G.edgeSet],
    4 ≤ q → G.IsBipartite → G.edgeFinset.card = q →
    (∀ v, ¬ G.IsIsolated v) → G.Connected → ¬ G.IsAcyclic →
    Tendsto (fun n : ℕ => (extremalNumber n G : ℝ) / n) atTop atTop →
    ∃ α c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ => (extremalNumber n G : ℝ) / (n : ℝ) ^ α) atTop (𝓝 c)

/-- Power-law extremal limit for multicyclic connected bipartite graphs (`5 ≤ q`, `q + 1 ≤ G.edgeFinset.card`, `4 * G.edgeFinset.card ≤ q ^ 2`). -/
def H2 : Prop :=
  ∀ (q : ℕ) (G : SimpleGraph (Fin q)) [Fintype G.edgeSet],
    5 ≤ q → G.IsBipartite → q + 1 ≤ G.edgeFinset.card → 4 * G.edgeFinset.card ≤ q ^ 2 →
    (∀ v, ¬ G.IsIsolated v) → G.Connected → ¬ G.IsAcyclic →
    Tendsto (fun n : ℕ => (extremalNumber n G : ℝ) / n) atTop atTop →
    ∃ α c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ => (extremalNumber n G : ℝ) / (n : ℝ) ^ α) atTop (𝓝 c)

theorem main : H1 → H2 → OMA.R_Erdos713_erdos_713_parts_i_R2.H1 := by
  intro h1 h2 q G hbip _ hiso hconn hnot_acyc hdiv
  classical
  have hq4 : 4 ≤ q := by
    by_contra hlt4
    exact small_order_vacuous (by omega) hbip hnot_acyc
  have hncard_e : G.edgeFinset.card = Nat.card G.edgeSet := by
    rw [Nat.card_eq_fintype_card, G.edgeFinset_card]
  have hge_q : q ≤ G.edgeFinset.card := by
    by_contra hlt_q
    rw [hncard_e] at hlt_q
    exact lt_order_edges_vacuous hconn hnot_acyc (by omega)
  have hmantel : 4 * G.edgeFinset.card ≤ q ^ 2 := by
    rw [hncard_e]
    exact bipartite_mantel_bound hbip
  by_cases heq_q : G.edgeFinset.card = q
  · exact h1 q G hq4 hbip heq_q hiso hconn hnot_acyc hdiv
  · have hge_q1 : q + 1 ≤ G.edgeFinset.card := by omega
    have hq5 : 5 ≤ q := by
      rcases eq_or_lt_of_le hq4 with rfl | hlt5
      · omega
      · omega
    exact h2 q G hq5 hbip hge_q1 hmantel hiso hconn hnot_acyc hdiv

end OMA.R_Erdos713_erdos_713_parts_i_R2_H1_R1
