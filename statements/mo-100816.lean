import Mathlib

/-!
# Maximal class of simple graphs of order `n` with mutually distinct numbers of spanning trees

Source: https://mathoverflow.net/questions/100816 (Jernej, 2012), going back to
J. Sedláček, *On the number of spanning trees of finite graphs*, Časopis pro pěstování
matematiky 94 (1969), 217–221.
Credit: @Timochouk

Let `A n` be the set of all integers `x` such that some connected simple graph on `n`
vertices has exactly `x` spanning trees, and let `|A n|` be its size. Sedláček showed
`|A n| = ω(n)` and asked whether `|A n| = ω(n ^ 2)`. The question also records the easy
bounds `|A n| ≤ n ^ (n - 2)` and `|A n| ≤ |A (n + 1)|`, a superpolynomial lower bound from
graphs with cut vertices, and the values `|A n| = 1, 1, 2, 5, 16, 65, 386, …` for
`n = 1, 2, 3, …`. Its precise open statement is the conjecture at the end:

  `|A n| = ω(k ^ n)` for every `k ∈ ℕ`,

that is, `|A n|` eventually exceeds every exponential. With Landau's `ω`, `f = ω(g)` means
`g = o(f)`, which is how it is stated below.

A spanning tree of a graph `G` on the vertex set `Fin n` is a subgraph that uses every
vertex and is a tree. Here it is a graph `H` on the same vertex set `Fin n` with `H ≤ G` and
`H.IsTree`. Distinct spanning trees are distinct edge sets, so they are counted as distinct
graphs `H`. For example, on `4` vertices the possible numbers are `1` (trees), `3` (a
triangle with a pendant edge), `4` (the `4`-cycle), `8` (`K₄` minus an edge) and `16`
(`K₄`), which gives the value `|A 4| = 5` of the question's table.

This file only states the conjecture; it proves nothing.
-/

namespace OMA.S_mo_100816

open Filter Asymptotics

/-- The number of spanning trees of a graph `G` on `Fin n`: the graphs `H ≤ G` on the same
vertex set that are trees. -/
noncomputable def spanningTreeCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  {H : SimpleGraph (Fin n) | H ≤ G ∧ H.IsTree}.ncard

/-- `A n`: the numbers of spanning trees that connected simple graphs on `n` vertices can
have. -/
def A (n : ℕ) : Set ℕ :=
  {x | ∃ G : SimpleGraph (Fin n), G.Connected ∧ spanningTreeCount G = x}

/-- The conjecture of the question: `|A n| = ω(k ^ n)` for every natural number `k`, i.e.
`k ^ n = o(|A n|)` as `n → ∞`. -/
theorem main : ∀ k : ℕ,
    (fun n : ℕ => (k : ℝ) ^ n) =o[atTop] (fun n : ℕ => ((A n).ncard : ℝ)) := by
  sorry

end OMA.S_mo_100816
