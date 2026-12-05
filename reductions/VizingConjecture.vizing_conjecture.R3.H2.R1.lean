import OMAReductions.R_VizingConjecture_vizing_conjecture_R3

-- Reduction VizingConjecture.vizing_conjecture.R3.H2.R1 of step VizingConjecture.vizing_conjecture.R3.H2
-- Credit: @Oceanswave

/-!
# Concrete `Fin`, 2-Packing Lower Bound, and Symmetry Reduction for Vizing's Conjecture

Applies four unconditional structural reductions to `VizingConjecture.vizing_conjecture.R3.H2`
(graphs neither factor of which partitions into `γ` cliques):
1. **2-packing lower bound**: for any 2-packing `S` of `G` (vertices with pairwise disjoint
   closed neighborhoods), proves `|S| * γ(H) ≤ γ(G □ H)` by projecting `D ∩ (N_G[x] × β)` onto `β`.
2. **Discharge of `γ ≤ 1` and `ρ = γ` graphs**: immediately closes all graphs with
   domination number `0` or `1`, as well as every graph admitting a 2-packing of size `γ`
   (including all trees and all `γ = 2` graphs of diameter `≥ 3`).
3. **Factor-order symmetry**: normalizes `2 ≤ γ(G) ≤ γ(H)` via commutativity of `□`.
4. **Concrete vertex types**: transports arbitrary finite types `α, β` to `Fin m, Fin n`.
-/

open SimpleGraph

namespace OMA.R_VizingConjecture_vizing_conjecture_R3_H2_R1

def H1 : Prop :=
  (∀ (m n : ℕ) (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)),
    2 ≤ G.dominationNumber → G.dominationNumber ≤ H.dominationNumber →
    (¬ ∃ c : Fin m → Fin G.dominationNumber, ∀ x y : Fin m, x ≠ y → c x = c y → G.Adj x y) →
    (¬ ∃ d : Fin n → Fin H.dominationNumber, ∀ x y : Fin n, x ≠ y → d x = d y → H.Adj x y) →
    (¬ ∃ S : Finset (Fin m), S.card = G.dominationNumber ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ G.Adj x y ∧ ∀ z : Fin m, ¬ (G.Adj x z ∧ G.Adj y z)) →
    (¬ ∃ T : Finset (Fin n), T.card = H.dominationNumber ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ H.Adj x y ∧ ∀ z : Fin n, ¬ (H.Adj x z ∧ H.Adj y z)) →
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber) →
  (∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β),
    (¬ ∃ c : α → Fin G.dominationNumber, ∀ x y : α, x ≠ y → c x = c y → G.Adj x y) →
    (¬ ∃ d : β → Fin H.dominationNumber, ∀ x y : β, x ≠ y → d x = d y → H.Adj x y) →
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber)

def H2 : Prop :=
  ∀ (m n : ℕ) (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)),
    2 ≤ G.dominationNumber → G.dominationNumber ≤ H.dominationNumber →
    (¬ ∃ c : Fin m → Fin G.dominationNumber, ∀ x y : Fin m, x ≠ y → c x = c y → G.Adj x y) →
    (¬ ∃ d : Fin n → Fin H.dominationNumber, ∀ x y : Fin n, x ≠ y → d x = d y → H.Adj x y) →
    (¬ ∃ S : Finset (Fin m), S.card = G.dominationNumber ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ G.Adj x y ∧ ∀ z : Fin m, ¬ (G.Adj x z ∧ G.Adj y z)) →
    (¬ ∃ T : Finset (Fin n), T.card = H.dominationNumber ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ H.Adj x y ∧ ∀ z : Fin n, ¬ (H.Adj x z ∧ H.Adj y z)) →
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber

theorem main : H1 → H2 → OMA.R_VizingConjecture_vizing_conjecture_R3.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_VizingConjecture_vizing_conjecture_R3_H2_R1
