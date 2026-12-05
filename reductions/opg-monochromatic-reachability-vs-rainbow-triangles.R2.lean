import OMAStatements.S_opg_monochromatic_reachability_vs_rainbow_triangles
import Mathlib
/-!
# Reduction opg-monochromatic-reachability-vs-rainbow-triangles.R2: split off monochromatic colourings
If every arc has the same colour, a vertex of maximum outdegree (a king) reaches every other
vertex in at most two steps, all in that colour.
* `H1`: monochromatic colourings;
* `H2`: colourings using at least two colours (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2
open OMA.S_opg_monochromatic_reachability_vs_rainbow_triangles

/-- Monochromatic colourings. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) (col : V → V → Fin 3),
    IsTournament G → (∃ k₀ : Fin 3, ∀ a b, col a b = k₀) →
    (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
        col a b ≠ col b c ∧ col b c ≠ col c a ∧ col a b ≠ col c a) ∨
    (∃ v : V, ∀ w : V, w ≠ v → ∃ k : Fin 3,
        Relation.TransGen (fun x y => G.Adj x y ∧ col x y = k) v w)

/-- Colourings that use at least two colours (the open core). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) (col : V → V → Fin 3),
    IsTournament G → (¬ ∃ k₀ : Fin 3, ∀ a b, col a b = k₀) →
    (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
        col a b ≠ col b c ∧ col b c ≠ col c a ∧ col a b ≠ col c a) ∨
    (∃ v : V, ∀ w : V, w ≠ v → ∃ k : Fin 3,
        Relation.TransGen (fun x y => G.Adj x y ∧ col x y = k) v w)

theorem main : H1 → H2 → type_of% @OMA.S_opg_monochromatic_reachability_vs_rainbow_triangles.main := by
  intro h1 h2 V _ _ G col hT
  by_cases hc : ∃ k₀ : Fin 3, ∀ a b, col a b = k₀
  · exact h1 V G col hT hc
  · exact h2 V G col hT hc

end OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2
