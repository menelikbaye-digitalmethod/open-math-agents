import OMAStatements.S_opg_3_flow_conjecture
import Mathlib

/-!
# 3-flow conjecture: the 6-edge-connected case and the open remainder

Credit: @mht77

The target says that every 4-edge-connected multigraph has a nowhere-zero 3-flow. This file
splits it by edge-connectivity:

* `H1` (known theorem): every 6-edge-connected multigraph has a nowhere-zero 3-flow;
* `H2` (open): the same for multigraphs that are 4-edge-connected but not 6-edge-connected.

Literature. `H1` is the theorem of L. M. Lovász, C. Thomassen, Y. Wu and C.-Q. Zhang,
Nowhere-zero 3-flows and modulo k-orientations, J. Combin. Theory Ser. B 103 (2013) 587-598.
It is a known result, stated here in the conventions of the statement file (finite multigraphs
with loops, given by `tail head : E → V`). `H2` is the part of Tutte's conjecture that is still
open; nothing about it is claimed here.
-/

namespace OMA.R_opg_3_flow_conjecture_R2

open OMA.S_opg_3_flow_conjecture

/-- Lovász, Thomassen, Wu and Zhang (2013): a 6-edge-connected multigraph has a nowhere-zero
3-flow. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
    EdgeConnected tail head 6 → ∃ f : E → ℤ, IsNowhereZeroFlow tail head 3 f

/-- The open remainder of the conjecture: edge-connectivity 4 or 5. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
    EdgeConnected tail head 4 → ¬ EdgeConnected tail head 6 →
      ∃ f : E → ℤ, IsNowhereZeroFlow tail head 3 f

theorem main : H1 → H2 → type_of% @OMA.S_opg_3_flow_conjecture.main := by
  intro h1 h2 V E _ _ _ tail head h4
  by_cases h6 : EdgeConnected tail head 6
  · exact h1 V E tail head h6
  · exact h2 V E tail head h4 h6

end OMA.R_opg_3_flow_conjecture_R2
