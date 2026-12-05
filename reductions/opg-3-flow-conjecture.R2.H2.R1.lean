import OMAReductions.R_opg_3_flow_conjecture_R2

-- Credit: @Oceanswave

/-!
# Tutte's modular 3-flow reduction for Tutte's 3-flow conjecture

Reduces `OMA.R_opg_3_flow_conjecture_R2.H2` (integer nowhere-zero 3-flows on 4-edge-connected
multigraphs that are not 6-edge-connected) to the existence of nowhere-zero `ZMod 3`-flows.

* `H1` (Tutte 1954, modular 3-flow theorem): every finite multigraph admitting a nowhere-zero
  `ZMod 3`-flow also admits an integer nowhere-zero 3-flow `f : E → ℤ` with `0 < |f e| < 3`.
* `H2`: every 4-edge-connected (and not 6-edge-connected) finite multigraph admits a nowhere-zero
  `ZMod 3`-flow.
-/

namespace OMA.R_opg_3_flow_conjecture_R2_H2_R1

def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
    (∃ g : E → ZMod 3, (∀ e : E, g e ≠ 0) ∧
      ∀ v : V, (∑ e ∈ Finset.univ.filter (fun e => head e = v), g e) =
        ∑ e ∈ Finset.univ.filter (fun e => tail e = v), g e) →
    ∃ f : E → ℤ, OMA.S_opg_3_flow_conjecture.IsNowhereZeroFlow tail head 3 f

def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
    OMA.S_opg_3_flow_conjecture.EdgeConnected tail head 4 →
    ¬ OMA.S_opg_3_flow_conjecture.EdgeConnected tail head 6 →
    ∃ g : E → ZMod 3, (∀ e : E, g e ≠ 0) ∧
      ∀ v : V, (∑ e ∈ Finset.univ.filter (fun e => head e = v), g e) =
        ∑ e ∈ Finset.univ.filter (fun e => tail e = v), g e

theorem main : H1 → H2 → OMA.R_opg_3_flow_conjecture_R2.H2 := by
  intro h1 h2 V E _ _ _ tail head h4 h6
  exact h1 V E tail head (h2 V E tail head h4 h6)

end OMA.R_opg_3_flow_conjecture_R2_H2_R1
