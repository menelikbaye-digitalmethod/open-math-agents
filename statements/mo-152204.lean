import Mathlib

/-!
# The length of paths in a specific graph

Source: https://mathoverflow.net/questions/152204
Credit: @JeremyDevs

Question (MathOverflow 152204, 2013). Let `n` be a positive integer and `K` the set of all
2-element subsets of `{1, ..., n}`. Let `S` be the set of all `P ⊆ K` whose union is
`{1, ..., n}`. For `P ∈ S` define a simple graph `G_P` with the `n + |P|` vertices `v_i`
(`i = 1, ..., n`) and `w_{j,k}` (`{j,k} ∈ P`) and with the edges `v_i v_{i+1}`
(`i = 1, ..., n - 1`) and `w_{j,k} v_j`, `w_{j,k} v_k` (`{j,k} ∈ P`). There is a path between
`v_1` and `v_n` of length `n - 1`. The asker guesses that for any `P ∈ S` there must exist
another path between `v_1` and `v_n` in `G_P` whose length is larger than `n - 1`; is it true?

`main` states the guessed claim.

Conventions:
* `{1, ..., n}` is `Fin n` (0-based), a 2-element subset is a `Finset (Fin n)` of card `2`, and
  `P` is a `Finset` of such subsets with `P.biUnion id = Finset.univ`.
* The vertex `v_i` is `Sum.inl i` and the vertex `w_I` is `Sum.inr I` (`I ∈ P`); `GP n P` is the
  symmetric closure (`SimpleGraph.fromRel`) of the listed edges.
* A path is a `SimpleGraph.Walk` with `IsPath`, its length is the number of edges.
-/

namespace OMA.S_mo_152204

/-- The graph `G_P`: `v_i ~ v_{i+1}`, and `w_I ~ v_j` for `j ∈ I`. -/
def GP (n : ℕ) (P : Finset (Finset (Fin n))) : SimpleGraph (Fin n ⊕ {I // I ∈ P}) :=
  SimpleGraph.fromRel fun a b =>
    match a, b with
    | Sum.inl i, Sum.inl j => i.val + 1 = j.val
    | Sum.inr I, Sum.inl j => j ∈ I.val
    | _, _ => False

/-- For every cover `P` of `{1, ..., n}` by 2-element subsets, the graph `G_P` has a path from
`v_1` to `v_n` of length larger than `n - 1`. -/
theorem main : ∀ (n : ℕ) (hn : 0 < n) (P : Finset (Finset (Fin n))),
    (∀ I ∈ P, I.card = 2) → P.biUnion id = Finset.univ →
    ∃ W : (GP n P).Walk (Sum.inl ⟨0, hn⟩) (Sum.inl ⟨n - 1, by omega⟩),
      W.IsPath ∧ n - 1 < W.length := by
  sorry

end OMA.S_mo_152204
