import Mathlib

/-!
# A problem on graph theory and complex numbers

Source: https://mathoverflow.net/questions/139906

Let `G = (V, E)` be a simple connected undirected graph with `n` vertices and let
`z_1, …, z_n` be complex numbers with `|z_1| = … = |z_n| = 1`. Suppose there are nonzero
reals `a_1, …, a_n` such that for every vertex `i`,
`z_i + ∑_{j adjacent to i} z_j = a_i z_i`.
Under what condition on the structure of `G` can we deduce that for some `z ∈ ℂ` and all `i`,
`z_i ∈ {z, -z}`? The question shows that the complete graph `K_n` has this property and asks:
*Beside `K_n`, is there any other graph with this property?*

`main` answers this last (yes/no) question affirmatively: there is a connected simple graph,
not complete, with the property. A disproof would show that the complete graphs are the only
connected graphs with the property.

Formalization notes:
* Graphs on `n` vertices are `SimpleGraph (Fin n)`; connected is `G.Connected`; not complete is
  `G ≠ ⊤` (`⊤` is the complete graph `K_n`).
* `ForcesSigns G` is the property of the question: for all `z : Fin n → ℂ` with `‖z i‖ = 1` and
  all `a : Fin n → ℝ` with `a i ≠ 0` satisfying `z i + ∑_{j ∈ N(i)} z j = a i * z i` for every
  `i` (`N(i)` the neighbour set of `i`), there is `w : ℂ` with `z i = w ∨ z i = -w` for all `i`.
* Neighbour sums use classical decidability of adjacency, which does not change their value.
-/

namespace OMA.S_mo_139906

open Classical in
/-- The property of the question for the graph `G` on `Fin n`. -/
def ForcesSigns {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ (z : Fin n → ℂ) (a : Fin n → ℝ), (∀ i, ‖z i‖ = 1) → (∀ i, a i ≠ 0) →
    (∀ i, z i + ∑ j ∈ G.neighborFinset i, z j = (a i : ℂ) * z i) →
    ∃ w : ℂ, ∀ i, z i = w ∨ z i = -w

/-- Besides the complete graphs, some other connected graph has the property. -/
theorem main : ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected ∧ G ≠ ⊤ ∧ ForcesSigns G := by
  sorry

end OMA.S_mo_139906
