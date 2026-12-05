import OMAStatements.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
import Mathlib
/-!
# Reduction opg-directed-cycle-of-length-twice-the-minimum-outdegree.R2: split on the maximum-to-minimum outdegree gap
* `H1`: every vertex has outdegree at least `2k` (a greedy walk then finds the path);
* `H2`: some vertex has outdegree below `2k` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R2
open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

/-- Every outdegree is at least `2k`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (k : ℕ),
    IsOriented G → (∀ v, k ≤ outdegree G v) →
    (∀ v, 2 * k ≤ outdegree G v) → HasDirectedPathOfLength G (2 * k)

/-- Some outdegree is below `2k` (the open core). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (k : ℕ),
    IsOriented G → (∀ v, k ≤ outdegree G v) →
    (∃ v, outdegree G v < 2 * k) → HasDirectedPathOfLength G (2 * k)

theorem main : H1 → H2 → type_of% @OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree.main := by
  intro h1 h2 V _ _ G _ k hO hk
  by_cases h : ∀ v, 2 * k ≤ outdegree G v
  · exact h1 V G k hO hk h
  · push_neg at h
    exact h2 V G k hO hk h

end OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R2
