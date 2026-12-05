import Mathlib

/-!
# One permuted perfect matching has no cycles

Title of the post: 'Number of spheres in complexes constructed from a Steiner Triple System'.

Source: https://mathoverflow.net/questions/472149

The posing sentences, quoted from the post (TeX as posted):

'Let $M$ be a perfect matching on an even number of vertices $n$, and let $\mathbb{S}_n$ be the symmetric group
on $n$ vertices. Next, we construct a graph $G_k := ([n], E)$ using $k$ randomly permuted perfect matchings,
i.e., we take uniformly at random $k$ permutations from $\mathbb{S}_n$, $\{\pi_i\}_{i=1}^k$, and apply them to
the perfect matching $M$ getting the edge set $E_k := \bigcup_{i=1}^k \pi_i(M)$.'

'Now, we would like to compute the expectation on the number of cycles in $G_k$, or its first homological group
over $\mathbb{Z_2}$. For $k=1$, it is obviously zero.'

Reading choices.
* The vertex set [n] is `Fin n`. A perfect matching M is a simple graph on `Fin n` in which every vertex has
  exactly one neighbour (this forces n to be even, which is not assumed separately).
* For one permutation π, G_1 has edge set π(M): the graph `M.map π.toEmbedding`.
* 'it is obviously zero' (k = 1): for every π the graph G_1 has no cycle (`IsAcyclic`). So the number of cycles
  is 0 for every outcome, and its expectation is 0. (For a graph this also makes the first homology over Z/2
  zero; that form is not stated, Mathlib has no homology of graphs.)
* The statements for k ≥ 2 and the post's question (the 2-dimensional analogue) are not formalized.

When this statement was written the page had no answers.
-/

namespace OMA.S_mo_472149

theorem main : ∀ (n : ℕ) (M : SimpleGraph (Fin n)), (∀ v, ∃! w, M.Adj v w) →
    ∀ π : Equiv.Perm (Fin n), (M.map π.toEmbedding).IsAcyclic := by
  sorry

end OMA.S_mo_472149
