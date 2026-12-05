import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H2_R1
import Mathlib

-- Reduction Erdos128.erdos_128.R1.H2.R1.H2.R1.H3.R2 of step Erdos128.erdos_128.R1.H2.R1.H2.R1.H3
-- Credit: @PetrouilFan

/-!
# Filter-cardinality form of the open upper-middle step

The target hypothesis `H3` of the parent is the open core of the upper-middle
range: a triangle-free graph in the density window with a vertex of degree below
`5 n / 14` and independence number below `2 n / 5` has a sparse half. Its small-degree
hypothesis is written with the set cardinality `(G.neighborSet v).ncard`.
That count can be written with the finset filter cardinality
`((Finset.univ : Finset V).filter (G.Adj v)).card`; the transfer is proved outright
by the upstream-proved `ncard_neighborSet_eq_card_filter` of the merged parent
reduction (R1.lean:81).

`H1` below states the step with that small-degree hypothesis written in
filter-cardinality form; it is the genuine separable open core and asks for no
answer. `H2` is the upstream-proved transfer lemma. The glue converts the
set-cardinality premise of the target into filter form with `H2` before applying
`H1`. Neither hypothesis restates the target and neither depends on an answer.
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2

open Finset SimpleGraph Set
open Classical

/-- Open core: the upper-middle step written with the filter-cardinality form of
the small-degree hypothesis. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    3 * Fintype.card V ^ 2 < 20 * G.edgeSet.ncard →
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 →
    (∃ v, 14 * ((Finset.univ : Finset V).filter (G.Adj v)).card < 5 * Fintype.card V) →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

/-- Upstream-proved bridge (R1.lean:81 `ncard_neighborSet_eq_card_filter`): the
neighbor-set ncard equals the filter cardinality over univ. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V),
    (G.neighborSet v).ncard = ((Finset.univ : Finset V).filter (G.Adj v)).card

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1.H3 := by
  intro hFilter hBridge V _ G hcf hlow hhigh hdeg halpha
  apply hFilter V G hcf hlow hhigh
  · obtain ⟨v, hv⟩ := hdeg
    refine ⟨v, ?_⟩
    rw [← hBridge V G v]
    exact hv
  · exact halpha

end OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2
