import Mathlib.Combinatorics.SimpleGraph.Coloring
import Mathlib.Data.Fin.VecNotation

/-!
# List reaping number (2-list colourability remark)

Source: https://mathoverflow.net/questions/380336 (2021).
Credit: @yhay81

The question defines a "list reaping number", a list-colouring variant of the reaping number,
and asks how it compares with the reaping number. A comment on the question explains, from
ordinary graph theory, why lists differ from plain colourings: the complete bipartite
graph `K_{3,3}` is 2-colourable but not 2-list-colourable; with sides `x₁, x₂, x₃` and
`x₄, x₅, x₆`, a worst-case list assignment is `L₁ = L₄ = {1, 2}`, `L₂ = L₅ = {1, 3}`,
`L₃ = L₆ = {2, 3}`.

Stated here: that remark. For `K_{3,3}` (`completeBipartiteGraph (Fin 3) (Fin 3)`, with sides
`Sum.inl i` and `Sum.inr i`), the graph is 2-colourable, every list `L v` has two elements,
and there is no proper colouring `c` with `c v ∈ L v` for every vertex `v`.

Not stated here: the list reaping number and the set-theoretic question about it.
-/

namespace OMA.S_mo_380336

/-- The lists `{1, 2}, {1, 3}, {2, 3}` on `x₁, x₂, x₃` and again on `x₄, x₅, x₆`. -/
def L (v : Fin 3 ⊕ Fin 3) : Finset ℕ :=
  ![({1, 2} : Finset ℕ), {1, 3}, {2, 3}] (Sum.elim id id v)

/-- `K_{3,3}` is 2-colourable but has no proper colouring from the lists `L`. -/
theorem main :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Colorable 2 ∧ (∀ v, (L v).card = 2) ∧
      ¬ ∃ c : Fin 3 ⊕ Fin 3 → ℕ, (∀ v, c v ∈ L v) ∧
        ∀ u v, (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u v → c u ≠ c v := by
  sorry

end OMA.S_mo_380336
