import OMAStatements.S_opg_m_n_cycle_covers
import Mathlib

namespace OMA.R_opg_m_n_cycle_covers_R1

open OMA.S_opg_m_n_cycle_covers SimpleGraph

private lemma isBinaryCycle_empty {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    IsBinaryCycle G ∅ := by
  refine ⟨fun _ he => (Finset.notMem_empty _ he).elim, fun v => ?_⟩
  simp

private lemma isBinaryCycle_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (heven : ∀ v : V, Even (G.degree v)) :
    IsBinaryCycle G G.edgeFinset := by
  refine ⟨fun e he => G.mem_edgeFinset.mp he, fun v => ?_⟩
  have hset : (Finset.univ.filter fun w => s(v, w) ∈ G.edgeFinset) = G.neighborFinset v := by
    ext w
    simp [G.mem_neighborFinset, G.mem_edgeFinset, G.mem_edgeSet]
  rw [hset, G.card_neighborFinset_eq_degree]
  exact heven v

/-- Every Eulerian graph (all vertex degrees even) has a `(5, 2)`-cycle-cover. -/
lemma eulerian_cycle_cover {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (heven : ∀ v : V, Even (G.degree v)) :
    ∃ C : Fin 5 → Finset (Sym2 V), (∀ i, IsBinaryCycle G (C i)) ∧
      ∀ e ∈ G.edgeSet, (Finset.univ.filter fun i => e ∈ C i).card = 2 := by
  let C : Fin 5 → Finset (Sym2 V) := fun i => if i = 0 ∨ i = 1 then G.edgeFinset else ∅
  refine ⟨C, fun i => ?_, fun e he => ?_⟩
  · dsimp only [C]
    split_ifs
    · exact isBinaryCycle_edgeFinset G heven
    · exact isBinaryCycle_empty G
  · have he_fin : e ∈ G.edgeFinset := G.mem_edgeFinset.mpr he
    have hfilt : (Finset.univ.filter fun i : Fin 5 => e ∈ C i) = ({0, 1} : Finset (Fin 5)) := by
      ext i
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      split_ifs with h
      · exact ⟨fun _ => h, fun _ => he_fin⟩
      · exact ⟨fun hmem => (Finset.notMem_empty _ hmem).elim, fun h01 => (h h01).elim⟩
    rw [hfilt, Finset.card_pair (by decide)]

/-- In a bridgeless graph, no vertex has degree `1`. -/
lemma bridgeless_degree_ne_one {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) (v : V) :
    G.degree v ≠ 1 := by
  intro hdeg
  rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_one] at hdeg
  obtain ⟨w, hw⟩ := hdeg
  have hvw : G.Adj v w := by
    rw [← G.mem_neighborFinset, hw]
    exact Finset.mem_singleton_self w
  apply hbr s(v, w) (G.mem_edgeSet.mpr hvw)
  rw [G.isBridge_iff]
  rintro ⟨p⟩
  cases p with
  | nil => exact G.ne_of_adj hvw rfl
  | @cons _ u _ hu _ =>
    have hu' : G.Adj v u ∧ s(v, u) ∉ ({s(v, w)} : Set (Sym2 V)) := by
      simpa [SimpleGraph.deleteEdges_adj] using hu
    have hu_mem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hu'.1
    rw [hw, Finset.mem_singleton] at hu_mem
    subst hu_mem
    exact hu'.2 (Set.mem_singleton s(v, u))

/-- Every bridgeless graph of max degree `≤ 2` is Eulerian, hence has a `(5, 2)`-cycle-cover. -/
lemma maxDegree_le_two_cycle_cover {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) (hmax : G.maxDegree ≤ 2) :
    ∃ C : Fin 5 → Finset (Sym2 V), (∀ i, IsBinaryCycle G (C i)) ∧
      ∀ e ∈ G.edgeSet, (Finset.univ.filter fun i => e ∈ C i).card = 2 := by
  apply eulerian_cycle_cover G
  intro v
  have hle : G.degree v ≤ 2 := (G.degree_le_maxDegree v).trans hmax
  have hne1 : G.degree v ≠ 1 := bridgeless_degree_ne_one G hbr v
  rcases Nat.lt_or_eq_of_le hle with hlt | h2
  · have h0 : G.degree v = 0 := by omega
    rw [h0]
    exact ⟨0, rfl⟩
  · rw [h2]
    exact ⟨1, rfl⟩

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
    3 ≤ G.maxDegree → (∃ v : V, Odd (G.degree v)) → G.Connected →
    ∃ C : Fin 5 → Finset (Sym2 V), (∀ i, IsBinaryCycle G (C i)) ∧
      ∀ e ∈ G.edgeSet, (Finset.univ.filter fun i => e ∈ C i).card = 2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
    3 ≤ G.maxDegree → (∃ v : V, Odd (G.degree v)) → ¬ G.Connected →
    ∃ C : Fin 5 → Finset (Sym2 V), (∀ i, IsBinaryCycle G (C i)) ∧
      ∀ e ∈ G.edgeSet, (Finset.univ.filter fun i => e ∈ C i).card = 2

theorem main : H1 → H2 → type_of% @OMA.S_opg_m_n_cycle_covers.main := by
  classical
  intro h1 h2 V _ _ G hbr
  by_cases heven : ∀ v : V, Even (G.degree v)
  · exact eulerian_cycle_cover G heven
  · push Not at heven
    obtain ⟨v, hv_not_even⟩ := heven
    have hv_odd : Odd (G.degree v) := Nat.not_even_iff_odd.mp hv_not_even
    by_cases hmax : G.maxDegree ≤ 2
    · exact maxDegree_le_two_cycle_cover G hbr hmax
    · push Not at hmax
      have hmax3 : 3 ≤ G.maxDegree := hmax
      by_cases hconn : G.Connected
      · exact h1 V G hbr hmax3 ⟨v, hv_odd⟩ hconn
      · exact h2 V G hbr hmax3 ⟨v, hv_odd⟩ hconn

end OMA.R_opg_m_n_cycle_covers_R1
