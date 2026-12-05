import OMAStatements.S_opg_bouchets_6_flow_conjecture
import Mathlib

/-!
# Bouchet's 6-flow conjecture: balanced bidirected graphs and the open remainder

Credit: @mht77

The target says that a finite bidirected multigraph with a nowhere-zero `k`-flow for some `k`
has a nowhere-zero `6`-flow. Call an edge ordinary when exactly one of its two arrowheads points
toward its end, so that it is a directed edge in the usual sense. Switching at a set of vertices
reverses every arrowhead next to a vertex of the set; it changes neither the set of flows nor
their values. A bidirected multigraph is balanced when some switching makes every edge ordinary,
that is, when it is a directed multigraph up to switching. Below a switching is a map
`s : V → Bool` (true on the vertices that are switched), and the arrowhead of `e` next to `src e`
points toward `src e` after switching exactly when `xor (inSrc e) (s (src e))` is true. This file
splits the target according to balance:

* `H1` (known theorem): the target for balanced bidirected multigraphs;
* `H2` (open): the target for bidirected multigraphs that are not balanced.

Literature. The conjecture is due to A. Bouchet, Nowhere-zero integral flows on a bidirected
graph, J. Combin. Theory Ser. B 34 (1983) 279-292. `H1` is a restatement of the 6-flow theorem of
P. D. Seymour, Nowhere-zero 6-flows, J. Combin. Theory Ser. B 30 (1981) 130-135: every bridgeless
multigraph has a nowhere-zero 6-flow (R. Diestel, Graph Theory, Theorem 6.6.1, with the short
proof of M. DeVos and K. Nurse, A short proof of Seymour's 6-flow theorem, arXiv:2307.04768). The
restatement uses only that switching preserves flows and that a directed multigraph with a
nowhere-zero integer flow has no bridge, because the net flow across a cut is zero. `H1` is a
known result, not new mathematics; this file only states it and proves nothing about it. `H2`
contains everything that is open in Bouchet's conjecture, and nothing about it is claimed here.
-/

namespace OMA.R_opg_bouchets_6_flow_conjecture_R2

open OMA.S_opg_bouchets_6_flow_conjecture

/-- Seymour's 6-flow theorem in the conventions of the statement file: if some switching `s`
makes every edge ordinary and there is a nowhere-zero `k`-flow for some `k`, then there is a
nowhere-zero `6`-flow. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V)
    (inSrc inTgt : E → Bool),
    (∃ s : V → Bool, ∀ e, xor (inSrc e) (s (src e)) ≠ xor (inTgt e) (s (tgt e))) →
    (∃ (k : ℕ) (φ : E → ℤ), IsNowhereZeroFlow src tgt inSrc inTgt k φ) →
      ∃ φ : E → ℤ, IsNowhereZeroFlow src tgt inSrc inTgt 6 φ

/-- The open remainder: the same conclusion when no switching makes every edge ordinary. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V)
    (inSrc inTgt : E → Bool),
    (¬ ∃ s : V → Bool, ∀ e, xor (inSrc e) (s (src e)) ≠ xor (inTgt e) (s (tgt e))) →
    (∃ (k : ℕ) (φ : E → ℤ), IsNowhereZeroFlow src tgt inSrc inTgt k φ) →
      ∃ φ : E → ℤ, IsNowhereZeroFlow src tgt inSrc inTgt 6 φ

theorem main : H1 → H2 → type_of% @OMA.S_opg_bouchets_6_flow_conjecture.main := by
  intro h1 h2 V E _ _ _ src tgt inSrc inTgt hflow
  by_cases hbal : ∃ s : V → Bool, ∀ e, xor (inSrc e) (s (src e)) ≠ xor (inTgt e) (s (tgt e))
  · exact h1 V E src tgt inSrc inTgt hbal hflow
  · exact h2 V E src tgt inSrc inTgt hbal hflow

end OMA.R_opg_bouchets_6_flow_conjecture_R2
