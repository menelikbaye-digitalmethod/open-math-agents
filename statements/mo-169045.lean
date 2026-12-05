import Mathlib

/-!
# The universal labeling of graph

Source: https://mathoverflow.net/questions/169045
Credit: @lightsmite

Ali Dehghan (MathOverflow, 2014-06-04): a universal labeling of a graph `G` is a labeling of the
edge set of `G` such that in every orientation of `G`, for every two adjacent vertices `v` and `u`,
the sums of the labels of the incoming edges of `v` and of `u` are different. The universal
labeling number `χ⃗_u(G)` is the minimum `k` such that `G` has a universal labeling from
`{1, 2, …, k}`. It satisfies `Δ(G) ≤ χ⃗_u(G) ≤ 2^Δ(G)`. Question: is there a polynomial function
`f` such that `χ⃗_u(G) ≤ f(Δ(G))` for every graph `G`?

The affirmative answer is stated (the question is open; a negative answer is the negation of
`main`).

Formalization notes.
* Graphs are finite simple graphs, given on `Fin n`; `Δ(G)` is Mathlib's `G.maxDegree`.
* An orientation picks for every edge `e` of `G` its head `toward e ∈ e`; its values off the edge
  set are irrelevant. The in-sum of `v` is the sum of `ℓ s(v, w)` over the neighbours `w` of `v`
  whose edge points to `v`.
* `χ⃗_u(G) ≤ f(Δ(G))` is written as: there is a universal labeling with every edge label in
  `{1, …, k}` for some natural `k` with `k ≤ f(Δ(G))`, i.e. every label `ℓ e` is a positive
  integer with `ℓ e ≤ f(Δ(G))`. The polynomial `f` has real coefficients and is evaluated at the
  natural number `Δ(G)`.
* Sanity check of the definitions (brute force, not part of the file): `χ⃗_u` is 1 for `K₂`, 2 for
  `P₃`, `P₄`, `C₄`, 4 for `K₃`, `K₄` and the star `K_{1,3}`, consistent with the bounds above.
-/

namespace OMA.S_mo_169045

/-- The sum of the labels of the edges at `v` whose orientation points to `v`. -/
def inSum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ℓ : Sym2 (Fin n) → ℕ)
    (toward : Sym2 (Fin n) → Fin n) (v : Fin n) : ℕ :=
  ∑ w ∈ G.neighborFinset v, if toward s(v, w) = v then ℓ s(v, w) else 0

/-- `ℓ` is a universal labeling of `G`: for every orientation of `G`, adjacent vertices have
different sums of incoming labels. -/
def IsUniversalLabeling {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ℓ : Sym2 (Fin n) → ℕ) : Prop :=
  ∀ toward : Sym2 (Fin n) → Fin n, (∀ e ∈ G.edgeSet, toward e ∈ e) →
    ∀ u v : Fin n, G.Adj u v → inSum G ℓ toward u ≠ inSum G ℓ toward v

theorem main :
    ∃ f : Polynomial ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      ∃ ℓ : Sym2 (Fin n) → ℕ, IsUniversalLabeling G ℓ ∧
        ∀ e ∈ G.edgeSet, 1 ≤ ℓ e ∧ (ℓ e : ℝ) ≤ f.eval (G.maxDegree : ℝ) := by
  sorry

end OMA.S_mo_169045
