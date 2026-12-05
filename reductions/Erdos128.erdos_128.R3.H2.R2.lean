import OMAReductions.R_Erdos128_erdos_128_R3
import Mathlib

-- Reduction Erdos128.erdos_128.R3.H2.R2 of step Erdos128.erdos_128.R3.H2
-- Credit: @PetrouilFan

/-!
# Filter-cardinality form of the higher-chromatic sparse-half step

The target step asks (under the higher-chromatic hypotheses) for a set `V'`
spanning at least half the vertices whose induced subgraph has at most `n²/50`
edges, written as the set-cardinality `50 * (G.induce V').edgeSet.ncard`. The
upstream-proved lemma `two_mul_induce_edgeSet_ncard` of the parent reduction
relates twice this induced edge count to a sum of internal filter-cardinalities:
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ u ∈ S, (S.filter (G.Adj u)).card.

`H1` states the step in that filter-cardinality form, seeking a finset `S`
spanning at least half the vertices with `25 * ∑ u∈S (S.filter (G.Adj u)).card
≤ n²`. This is the genuine separable open core and asks for no answer. `H2` is
the upstream-proved `two_mul_induce_edgeSet_ncard` bridge. The glue converts
the filter-form conclusion back to the set-cardinality form using `H2`
(`50·edge = 25·(2·edge) = 25·sum`). Neither hypothesis restates the target and
neither depends on an answer.
-/

namespace OMA.R_Erdos128_erdos_128_R3_H2_R2

open Classical
open AdditiveCombinatorics Filter Real Set
open scoped Topology

/-- Open core: the higher-chromatic sparse-half step in filter-cardinality form. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    4 ∣ Fintype.card V → (¬ G.Colorable 3) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
      ∃ S : Finset V, 2 * S.card + 1 ≥ Fintype.card V ∧
        25 * (∑ u ∈ S, (S.filter (G.Adj u)).card) ≤ Fintype.card V ^ 2

/-- Upstream-proved bridge (`two_mul_induce_edgeSet_ncard`): twice the induced
edge count equals the sum of internal filter-cardinalities. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ∀ S : Finset V,
      2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ u ∈ S, (S.filter (G.Adj u)).card

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R3.H2 := by
  classical
  intro hOpen hBridge V _ G hcf h4 hnoncol hexp htau hmatch
  obtain ⟨S, hSsize, hSsum⟩ := hOpen V G hcf h4 hnoncol hexp htau hmatch
  refine ⟨(S : Set V), ?_, ?_⟩
  · simpa only [Set.ncard_coe_finset] using hSsize
  · have h2 := hBridge G S
    calc
      50 * (G.induce (S : Set V)).edgeSet.ncard
          = 25 * (2 * (G.induce (S : Set V)).edgeSet.ncard) := by ring
      _ = 25 * (∑ u ∈ S, (S.filter (G.Adj u)).card) := by rw [h2]
      _ ≤ Fintype.card V ^ 2 := hSsum

end OMA.R_Erdos128_erdos_128_R3_H2_R2
