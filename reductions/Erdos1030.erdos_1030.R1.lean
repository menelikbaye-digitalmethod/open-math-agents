import FormalConjectures.ErdosProblems.«1030»
import Mathlib

-- Reduction Erdos1030.erdos_1030.R1 of Erdős Problem 1030
-- Credit: @Saschadss

/-!
# Cauchy convergence and Burr–Erdős–Faudree–Schelp off-diagonal graph reduction for Erdős Problem 1030

Reduces `Erdos1030.erdos_1030` (existence of `c > 0` and `L > 1 + c` such that
`R(k + 1, k) / R(k, k) → L`) to two genuinely independent milestones:

* `H1` (Cauchy criterion for consecutive Ramsey ratios): the sequence `R(k + 1, k) / R(k, k)`
  satisfies the Cauchy condition without naming a candidate limit `L`.
* `H2` (Burr–Erdős–Faudree–Schelp off-diagonal Ramsey graph construction): there exists `δ > 0`
  such that eventually for all `k`, there is a graph `G` on `⌊(1 + δ) * R(k, k)⌋₊` vertices
  with neither a `(k + 1)`-clique nor a `k`-independent set.

Inside `main`, we prove completely in Lean 4:
1. Off-diagonal Erdős–Szekeres finiteness (`forcesClique_choose_offdiag`) and exact
   graph-existence lower bound (`lt_classicalRamsey_of_cliqueFree`).
2. Linear baseline lower bound `k ≤ R(k, k)` for every `k ≥ 1`, ensuring `0 < R(k, k)`.
3. Completeness of `ℝ` (`cauchySeq_tendsto_of_complete`) turning `H1` into convergence to `L`.
4. Limit comparison (`ge_of_tendsto`) turning `H2` into `L ≥ 1 + δ > 1 + δ / 2`.
-/

namespace OMA.R_Erdos1030_erdos_1030_R1

open Filter SimpleGraph
open scoped Topology Classical

/-- Cauchy criterion for the consecutive Ramsey ratio `R(k + 1, k) / R(k, k)`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k m : ℕ, K ≤ k → K ≤ m →
    |(SimpleGraph.classicalRamsey (k + 1) k : ℝ) / (SimpleGraph.classicalRamsey k k : ℝ) -
      (SimpleGraph.classicalRamsey (m + 1) m : ℝ) / (SimpleGraph.classicalRamsey m m : ℝ)| < ε

/-- Burr–Erdős–Faudree–Schelp off-diagonal lower-bound graphs on `⌊(1 + δ) * R(k, k)⌋₊` vertices
avoiding both `(k + 1)`-cliques in `G` and `k`-cliques in `Gᶜ`. -/
def H2 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in atTop,
    ∃ G : SimpleGraph (Fin ⌊(1 + δ) * (SimpleGraph.classicalRamsey k k : ℝ)⌋₊),
      G.CliqueFree (k + 1) ∧ Gᶜ.CliqueFree k

lemma forcesClique_mono_offdiag {n m k l : ℕ} (hnm : n ≤ m)
    (hn : ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree l)) :
    ∀ G : SimpleGraph (Fin m), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree l) := by
  intro G hG
  let e : Fin n ↪ Fin m := Fin.castLEEmb hnm
  let H := G.comap e
  let f : H ↪g G := SimpleGraph.Embedding.comap e G
  exact hn H ⟨hG.1.comap f.isContained, hG.2.comap f.complEquiv.isContained⟩

lemma forcesClique_choose_offdiag (k l : ℕ) :
    ∀ G : SimpleGraph (Fin ((l + k).choose l)), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree l) := by
  intro G hG
  let c (s : Finset (Fin ((l + k).choose l))) : Bool :=
    decide (G.IsClique (s : Set _))
  rcases Combinatorics.Diagonal.hasRamseyProperty_choose l k c Finset.univ (by simp)
    with ⟨s, _, hs, hm⟩ | ⟨s, _, hs, hm⟩
  · apply hG.2 s
    refine ⟨?_, hs⟩
    intro x hx y hy hxy
    have hc := hm {x, y}
      (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)) (Finset.card_pair hxy)
    have hn : ¬ G.Adj x y := by simpa [c, hxy] using hc
    exact (G.compl_adj x y).2 ⟨hxy, hn⟩
  · apply hG.1 s
    refine ⟨?_, hs⟩
    intro x hx y hy hxy
    have hc := hm {x, y}
      (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)) (Finset.card_pair hxy)
    simpa [c, hxy] using hc

lemma lt_classicalRamsey_of_cliqueFree {n k l : ℕ}
    (hG : ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧ Gᶜ.CliqueFree l) :
    n < SimpleGraph.classicalRamsey k l := by
  have heq : SimpleGraph.classicalRamsey k l = sInf {m | ∀ G : SimpleGraph (Fin m),
      ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree l)} := by
    simp only [SimpleGraph.classicalRamsey, SimpleGraph.graphRamsey,
      not_and_or, SimpleGraph.not_cliqueFree_iff_top_isContained]
  have hmem : SimpleGraph.classicalRamsey k l ∈ {m | ∀ G : SimpleGraph (Fin m),
      ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree l)} :=
    heq ▸ Nat.sInf_mem ⟨_, forcesClique_choose_offdiag k l⟩
  by_contra hle
  push Not at hle
  obtain ⟨G, hG1, hG2⟩ := hG
  exact forcesClique_mono_offdiag hle hmem G ⟨hG1, hG2⟩

lemma le_classicalRamsey_diag {k : ℕ} (hk : 1 ≤ k) :
    k ≤ SimpleGraph.classicalRamsey k k := by
  have hlt : k - 1 < SimpleGraph.classicalRamsey k k := by
    apply lt_classicalRamsey_of_cliqueFree
    refine ⟨(⊤ : SimpleGraph (Fin (k - 1))), ?_, ?_⟩
    · intro S hS
      have hcard : S.card ≤ k - 1 := by
        simpa [Fintype.card_fin] using Finset.card_le_univ S
      have hEq : S.card = k := hS.2
      omega
    · intro S hS
      have hcard : S.card ≤ k - 1 := by
        simpa [Fintype.card_fin] using Finset.card_le_univ S
      have hEq : S.card = k := hS.2
      omega
  omega

theorem main : H1 → H2 → type_of% @Erdos1030.erdos_1030 := by
  intro h1 h2
  let f : ℕ → ℝ := fun k =>
    (SimpleGraph.classicalRamsey (k + 1) k : ℝ) / (SimpleGraph.classicalRamsey k k : ℝ)
  have hcauchy : CauchySeq f := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := h1 ε hε
    refine ⟨K, fun k hk m hm => ?_⟩
    rw [Real.dist_eq]
    exact hK k m hk hm
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  obtain ⟨δ, hδ, hGev⟩ := h2
  have hge : ∀ᶠ k : ℕ in atTop, 1 + δ ≤ f k := by
    filter_upwards [eventually_ge_atTop 1, hGev] with k hk hG
    have hlt : ⌊(1 + δ) * (SimpleGraph.classicalRamsey k k : ℝ)⌋₊ <
        SimpleGraph.classicalRamsey (k + 1) k :=
      lt_classicalRamsey_of_cliqueFree hG
    have hltR : (1 + δ) * (SimpleGraph.classicalRamsey k k : ℝ) <
        (SimpleGraph.classicalRamsey (k + 1) k : ℝ) :=
      Nat.lt_of_floor_lt hlt
    have hRpos : (0 : ℝ) < (SimpleGraph.classicalRamsey k k : ℝ) := by
      have : 0 < SimpleGraph.classicalRamsey k k :=
        lt_of_lt_of_le (by omega) (le_classicalRamsey_diag hk)
      exact_mod_cast this
    exact ((lt_div_iff₀ hRpos).mpr hltR).le
  have hLge : 1 + δ ≤ L := ge_of_tendsto hL hge
  refine ⟨δ / 2, by linarith, L, hL, by linarith⟩

end OMA.R_Erdos1030_erdos_1030_R1
