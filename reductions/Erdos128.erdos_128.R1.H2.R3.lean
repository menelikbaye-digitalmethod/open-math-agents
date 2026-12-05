import OMAReductions.R_Erdos128_erdos_128_R1
import Mathlib

-- Reduction Erdos128.erdos_128.R1.H2.R3 of step Erdos128.erdos_128.R1.H2
-- Credit: @PetrouilFan

/-!
# Filter-cardinality form of the sparse-half step

The target step asks for a set `V'` spanning at least half the vertices whose
induced subgraph has at most `n²/50` edges, written as the set-cardinality
`50 * (G.induce V').edgeSet.ncard`. The upstream-proved lemma `two_mul_induce`
of the parent reduction relates twice this induced edge count to the sum over
the vertex set of the internal filter-cardinalities:
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ v ∈ S, (S.filter (G.Adj v)).card.

`H1` states the step in that filter-cardinality form, seeking a finset `S`
spanning at least half the vertices with `25 * ∑ v∈S (S.filter (G.Adj v)).card
≤ n²`. This is the genuine separable open core and asks for no answer. `H2` is
the upstream-proved `two_mul_induce` bridge. The glue converts the filter-form
conclusion back to the set-cardinality form using `H2` (`50·edge = 25·(2·edge)
= 25·sum`). Neither hypothesis restates the target and neither depends on an
answer.
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R3

open Classical
open AdditiveCombinatorics Filter Real Set
open scoped Topology

/-- Open core: the sparse-half step in filter-cardinality form. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    2 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard →
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 →
      ∃ S : Finset V, 2 * S.card + 1 ≥ Fintype.card V ∧
        25 * (∑ v ∈ S, (S.filter (G.Adj v)).card) ≤ Fintype.card V ^ 2

/-- Upstream-proved bridge (parent `two_mul_induce`): twice the induced edge
count equals the sum of internal filter-cardinalities. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ∀ S : Finset V,
      2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ v ∈ S, (S.filter (G.Adj v)).card

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1.H2 := by
  classical
  intro hOpen hBridge V _ G hcf hlow hhigh
  obtain ⟨S, hSsize, hSsum⟩ := hOpen V G hcf hlow hhigh
  refine ⟨(S : Set V), ?_, ?_⟩
  · simpa only [Set.ncard_coe_finset] using hSsize
  · have h2 := hBridge G S
    calc
      50 * (G.induce (S : Set V)).edgeSet.ncard
          = 25 * (2 * (G.induce (S : Set V)).edgeSet.ncard) := by ring
      _ = 25 * (∑ v ∈ S, (S.filter (G.Adj v)).card) := by rw [h2]
      _ ≤ Fintype.card V ^ 2 := hSsum

end OMA.R_Erdos128_erdos_128_R1_H2_R3
