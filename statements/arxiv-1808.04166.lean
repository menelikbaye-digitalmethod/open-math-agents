import Mathlib

/-!
# Entropy of the number of colours seen after rolling properly coloured dice

Source: C. Pelekis, *On the Shannon entropy of the number of vertices with zero in-degree in
randomly oriented hypergraphs*, https://arxiv.org/abs/1808.04166 (Conjecture 1.3)

Let `m ≥ n > r ≥ 2`. A configuration of `m` dice with `r` sides, properly coloured with `n`
colours, is an `r`-uniform multi-hypergraph `H` on `n` vertices with `m` edges (the class
`D_{n,m,r}`). A random orientation points each edge at one of its `r` vertices, uniformly and
independently. `X_H` is the number of vertices with nonzero in-degree, that is, the number of
different colours seen.

**Conjecture 1.3.** If `H ∈ D_{n,m,r}` satisfies `H(X_H) ≥ H(X_G)` for all `G ∈ D_{n,m,r}`, then
`|deg_H(v₁) - deg_H(v₂)| ≤ 1` for all vertices `v₁, v₂`.

## Formalization notes

* Vertices are `Fin n` and edges are indexed by `Fin m`, so repeated edges are allowed.
* The orientations of `E` are the functions `o` with `o i ∈ E i`, i.e. `Fintype.piFinset E`;
  each has probability `1 / r^m`.
* The Shannon entropy is taken in bits, `-∑ p log₂ p`, over the values `0, …, n` of `X`
  (with `0 * log 0 = 0`, as `Real.logb 2 0 = 0`).
-/

namespace OMA.S_arxiv_1808_04166

/-- Number of distinct vertices hit by the orientation `o`. -/
def hits {n m : ℕ} (o : Fin m → Fin n) : ℕ := (Finset.univ.image o).card

/-- `P(X_E = k)` for the random orientation of the `r`-uniform multi-hypergraph `E`. -/
noncomputable def prob {n m : ℕ} (r : ℕ) (E : Fin m → Finset (Fin n)) (k : ℕ) : ℝ :=
  (((Fintype.piFinset E).filter fun o => hits o = k).card : ℝ) / (r : ℝ) ^ m

/-- The Shannon entropy (in bits) of `X_E`. -/
noncomputable def entropy {n m : ℕ} (r : ℕ) (E : Fin m → Finset (Fin n)) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), -(prob r E k) * Real.logb 2 (prob r E k)

/-- The degree of `v`: the number of edges containing it. -/
def deg {n m : ℕ} (E : Fin m → Finset (Fin n)) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun i => v ∈ E i).card

/-- Conjecture 1.3 of Pelekis. -/
theorem main :
    ∀ m n r : ℕ, n ≤ m → r < n → 2 ≤ r →
      ∀ E : Fin m → Finset (Fin n), (∀ i, (E i).card = r) →
        (∀ F : Fin m → Finset (Fin n), (∀ i, (F i).card = r) → entropy r F ≤ entropy r E) →
        ∀ v₁ v₂, deg E v₁ ≤ deg E v₂ + 1 := by
  sorry

end OMA.S_arxiv_1808_04166
