import OMAStatements.S_opg_4_flow_conjecture
import Mathlib

/-!
# 4-flow conjecture: the 4-edge-connected case and the open remainder

Credit: @mht77

The target says that every bridgeless multigraph with no Petersen minor has a nowhere-zero
4-flow. This file splits it by edge-connectivity. A multigraph is 4-edge-connected when it stays
connected after deleting any set of fewer than 4 edges; this is written out with the statement
file's conventions (`tail head : E → V`, connectivity as `Relation.ReflTransGen` of adjacency),
in the same form as the definition `EdgeConnected` of the merged statement of the 3-flow
conjecture.

* `H1` (known theorem): every 4-edge-connected multigraph has a nowhere-zero 4-flow;
* `H2` (open): a bridgeless multigraph with no Petersen minor that is not 4-edge-connected has a
  nowhere-zero 4-flow.

Literature. `H1` is Jaeger's theorem: F. Jaeger, Flows and generalized coloring theorems in
graphs, J. Combin. Theory Ser. B 26 (1979) 205-216; see R. Diestel, Graph Theory,
Proposition 6.4.4, where it is derived from the tree-packing theorem of Nash-Williams (1961) and
Tutte (1961) (Theorem 2.4.1 and Corollary 2.4.2 there: a 4-edge-connected multigraph has two
edge-disjoint spanning trees). It is a known result, stated here for finite multigraphs with
loops; neither bridgelessness nor the absence of a Petersen minor is needed for it. `H2` is the
part of Tutte's conjecture that is still open; nothing about it is claimed here.
-/

namespace OMA.R_opg_4_flow_conjecture_R2

open OMA.S_opg_4_flow_conjecture

/-- Jaeger (1979): a 4-edge-connected multigraph has a nowhere-zero 4-flow. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
    (∀ S : Finset E, S.card < 4 → ∀ u w : V,
      Relation.ReflTransGen
        (fun x y => ∃ e : E, e ∉ S ∧ ((tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x)))
        u w) →
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 4 f

/-- The open remainder of the conjecture: the multigraph is not 4-edge-connected. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
    Bridgeless tail head → ¬ HasMinor tail head petersen →
    ¬ (∀ S : Finset E, S.card < 4 → ∀ u w : V,
      Relation.ReflTransGen
        (fun x y => ∃ e : E, e ∉ S ∧ ((tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x)))
        u w) →
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 4 f

theorem main : H1 → H2 → type_of% @OMA.S_opg_4_flow_conjecture.main := by
  intro h1 h2 V E _ _ _ tail head hb hp
  by_cases h4 : ∀ S : Finset E, S.card < 4 → ∀ u w : V,
      Relation.ReflTransGen
        (fun x y => ∃ e : E, e ∉ S ∧ ((tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x)))
        u w
  · exact h1 V E tail head h4
  · exact h2 V E tail head hb hp h4

end OMA.R_opg_4_flow_conjecture_R2
