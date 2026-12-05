import Mathlib

/-!
# Show existence maximal clique of order s in an multigraph where each vertex is colored with a set of colors

Source: https://mathoverflow.net/questions/224787
Credit: @JeremyDevs

Question (MathOverflow 224787). Each of `n` vertices `v_1, …, v_n` is colored with a set
`f(v_i)` of at most `m` colors from an infinite set of colors, and every two vertices share a
color. Let `F(n, m)` be the largest `s` such that for every such coloring there is a set of `s`
vertices all of which share a common color. What method can be used to determine `F(n, m)` for
general `n` and `m`?

`main` formalizes the lower bound `F(n, m) ≥ 1 + (n - 1)/m` proved in the answer on the page: in
every such coloring some color is shared by at least `1 + (n - 1)/m` vertices.

Conventions:
* Vertices are `Fin n`, colors are natural numbers (an infinite set of colors), and the coloring
  is `f : Fin n → Finset ℕ` with `(f i).card ≤ m`.
* "Every pair of vertices has an edge in common" is `(f i ∩ f j).Nonempty` for `i ≠ j`.
* The number of vertices sharing the color `c` is `(univ.filter (fun i => c ∈ f i)).card`; the
  bound `s ≥ 1 + (n - 1)/m` is written without division as `n - 1 + m ≤ m * s`.
* We assume `n ≥ 2`: for a single vertex with an empty color set no color is shared at all.
* The open-ended part (a general method, exact values) is not formalized.
-/

namespace OMA.S_mo_224787

/-- In every coloring of `n ≥ 2` vertices by sets of at most `m` colors in which any two vertices
share a color, some color is shared by at least `1 + (n - 1)/m` vertices. -/
theorem main : ∀ (n m : ℕ) (f : Fin n → Finset ℕ), 2 ≤ n → (∀ i, (f i).card ≤ m) →
    (∀ i j, i ≠ j → (f i ∩ f j).Nonempty) →
    ∃ c : ℕ, n - 1 + m ≤ m * (Finset.univ.filter (fun i => c ∈ f i)).card := by
  sorry

end OMA.S_mo_224787
