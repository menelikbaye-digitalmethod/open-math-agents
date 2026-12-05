import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Order.Group.End

/-!
# Vertex in a graph whose stabilizer (in a given group $\Gamma$ of automorphisms) does not fix any neighbour vertex?

Source: https://mathoverflow.net/questions/338642.
Credit: @yhay81

Let `G` be a finite connected graph and `Γ` a subgroup of its automorphism group. The question
calls a vertex `v` a `Γ`-pivot vertex when for every neighbour `w` of `v` some `γ ∈ Γ` with
`γ v = v` moves `w` (`γ w ≠ w`), and asks whether this property has an established name. Among its
examples it states: if `G` is a finite tree, then no matter the group `Γ`, there is at most one
`Γ`-pivot vertex.

Stated here: that example, for every finite tree `G` and every subgroup `Γ` of `G ≃g G`.

Not stated here: the actual question (an established name for the property) and the other
examples of the question.
-/

namespace OMA.S_mo_338642

/-- `v` is a `Γ`-pivot vertex: the stabilizer of `v` in `Γ` fixes no neighbour of `v`. -/
def IsPivot {V : Type} (G : SimpleGraph V) (Γ : Subgroup (G ≃g G)) (v : V) : Prop :=
  ∀ w, G.Adj v w → ∃ γ ∈ Γ, γ v = v ∧ γ w ≠ w

/-- In a finite tree there is at most one `Γ`-pivot vertex, for every group `Γ` of
automorphisms. -/
theorem main :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.IsTree →
      ∀ (Γ : Subgroup (G ≃g G)) (u v : V), IsPivot G Γ u → IsPivot G Γ v → u = v := by
  sorry

end OMA.S_mo_338642
