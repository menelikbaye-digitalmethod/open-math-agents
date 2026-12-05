import Mathlib

/-!
# Valid station-level charger assignment inequality

Waquar Kaleem, Taner Cokyasar, Jeffrey Larson, Omer Verbas, and Tanveer Hossain
Bhuiyan, *Extreme-Scale EV Charging Infrastructure Planning for Last-Mile
Delivery Using High-Performance Parallel Computing*, Theorem 1.
https://arxiv.org/abs/2502.05152

Each household is assigned exactly one feasible station and charger type by
constraint (5) of model G. At each feasible station the sum of that household's
binary charger assignments is at most one. The other constraints of G are
unneeded for this implication.
-/

namespace OMA.S_arxiv_2502_05152

open scoped BigOperators

theorem main : ∀ {I J K : Type*} [DecidableEq J] (stations : I → Finset J)
    (chargers : Finset K) (x : I → J → K → ℕ)
    (binary : ∀ i j k, j ∈ stations i → k ∈ chargers → x i j k = 0 ∨ x i j k = 1)
    (assignment : ∀ i, ∑ j ∈ stations i, ∑ k ∈ chargers, x i j k = 1) ,
    ∀ i j, j ∈ stations i → ∑ k ∈ chargers, x i j k ≤ 1 := by
  sorry

end OMA.S_arxiv_2502_05152
