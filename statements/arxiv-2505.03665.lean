import Mathlib

/-!
# Symmetric joint distribution of max leaves at a vertex and max twin class size minus 1

Source: https://arxiv.org/abs/2505.03665

Credit: @max-otc

Claim: on unlabeled simple connected graphs with n vertices, the pair (maximal number of leaves attached to a single vertex, size of the largest set of vertices sharing the same closed neighborhood minus 1) has a symmetric joint distribution. That is, for all n, i, j, the number of isomorphism classes with parameters (i, j) equals the number with parameters (j, i).
Conventions: unlabeled graphs are isomorphism classes of graphs on Fin n; n ranges over all naturals (n = 0 gives 0 on both sides since connected graphs are nonempty).
Not stated here: the explicit bijection (stated in the source to be an open problem).
-/

namespace OMA.S_arxiv_2505_03665

/-- Number of leaves (degree-1 neighbors) attached to vertex v. -/
noncomputable def leafCount {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  Set.ncard {w : Fin n | G.Adj v w ∧ (G.neighborSet w).ncard = 1}

/-- Maximal number of leaves attached to a vertex. -/
noncomputable def maxLeaves {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Finset.univ.sup (leafCount G)

/-- Number of vertices sharing the same closed neighborhood as v. -/
noncomputable def twinCount {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  Set.ncard {w : Fin n | insert w (G.neighborSet w) = insert v (G.neighborSet v)}

/-- Size of the largest set of vertices with the same closed neighborhood, minus 1. -/
noncomputable def maxTwin {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Finset.univ.sup (fun v => twinCount G v - 1)

/-- Number of isomorphism classes of connected graphs on n vertices with parameters (i, j). -/
noncomputable def classCount (n i j : ℕ) : ℕ :=
  Set.ncard {c : Set (SimpleGraph (Fin n)) | ∃ G : SimpleGraph (Fin n),
    G.Connected ∧ maxLeaves G = i ∧ maxTwin G = j ∧ c = {H | Nonempty (H ≃g G)}}

theorem main : ∀ n i j : ℕ, classCount n i j = classCount n j i := by
  sorry

end OMA.S_arxiv_2505_03665
