import OMAReductions.R_opg_3_flow_conjecture_R2
import Mathlib

/-!
# 6-edge-connected multigraphs: 3-flows through modulo 3 orientations

Credit: @mht77

The step `opg-3-flow-conjecture.R2.H1` (every 6-edge-connected multigraph has a nowhere-zero
3-flow) is split along the classical route through modulo 3 orientations.

An orientation is a map `o : E → Bool`: the edge `e` runs from `tail e` to `head e` when `o e`
is true and from `head e` to `tail e` otherwise. It is a modulo 3 orientation when, at every
vertex, the number of edges leaving it is congruent modulo 3 to the number of edges entering it
(a loop is counted once on each side).

* `H1`: a multigraph with a modulo 3 orientation has a nowhere-zero 3-flow;
* `H2`: every 6-edge-connected multigraph has a modulo 3 orientation.

Literature. Both are known theorems; this is a formalization, not new mathematics. `H1` is the
case k = 3 of Tutte's theorem that a multigraph with a nowhere-zero flow with values in the
integers modulo k has a nowhere-zero integer k-flow (R. Diestel, Graph Theory, Theorem 6.3.3,
attributed there to Tutte 1950; Wu, Ye, Zang and Zhang cite the equivalence with modulo 3
orientations from W. T. Tutte, On the imbedding of linear graphs in surfaces, Proc. London Math.
Soc. 51 (1949) 474-483). `H2` is the main result of L. M. Lovász, C. Thomassen, Y. Wu and C.-Q. Zhang,
Nowhere-zero 3-flows and modulo k-orientations, J. Combin. Theory Ser. B 103 (2013) 587-598.
-/

namespace OMA.R_opg_3_flow_conjecture_R2_H1_R1

open OMA.S_opg_3_flow_conjecture

/-- Tutte: a modulo 3 orientation yields a nowhere-zero 3-flow. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
    (∃ o : E → Bool, ∀ v : V,
      (Finset.univ.filter (fun e => (if o e then tail e else head e) = v)).card ≡
        (Finset.univ.filter (fun e => (if o e then head e else tail e) = v)).card [MOD 3]) →
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 3 f

/-- Lovász, Thomassen, Wu and Zhang: a 6-edge-connected multigraph has a modulo 3 orientation. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
    EdgeConnected tail head 6 →
    ∃ o : E → Bool, ∀ v : V,
      (Finset.univ.filter (fun e => (if o e then tail e else head e) = v)).card ≡
        (Finset.univ.filter (fun e => (if o e then head e else tail e) = v)).card [MOD 3]

theorem main : H1 → H2 → OMA.R_opg_3_flow_conjecture_R2.H1 := by
  intro h1 h2 V E _ _ _ tail head h6
  exact h1 V E tail head (h2 V E tail head h6)

end OMA.R_opg_3_flow_conjecture_R2_H1_R1
