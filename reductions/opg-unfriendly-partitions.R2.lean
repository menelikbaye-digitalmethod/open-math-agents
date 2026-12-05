import OMAStatements.S_opg_unfriendly_partitions
import Mathlib
/-!
# Reduction opg-unfriendly-partitions.R2: split by bipartiteness
A proper 2-colouring is an unfriendly partition: no vertex has a neighbour in its own class.
* `H1`: countably infinite graphs that are `2`-colourable (bipartite);
* `H2`: countably infinite graphs that are not `2`-colourable (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_opg_unfriendly_partitions_R2
open OMA.S_opg_unfriendly_partitions

/-- Bipartite countably infinite graphs. -/
def H1 : Prop := ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V),
    G.Colorable 2 → ∃ c : V → Bool, IsUnfriendly G c

/-- Non-bipartite countably infinite graphs (the open core). -/
def H2 : Prop := ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V),
    ¬ G.Colorable 2 → ∃ c : V → Bool, IsUnfriendly G c

theorem main : H1 → H2 → type_of% @OMA.S_opg_unfriendly_partitions.main := by
  intro h1 h2 V _ _ G
  by_cases h : G.Colorable 2
  · exact h1 V G h
  · exact h2 V G h

end OMA.R_opg_unfriendly_partitions_R2
