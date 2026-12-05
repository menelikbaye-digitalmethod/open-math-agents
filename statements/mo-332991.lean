import Mathlib

/-!
# Recover unknown vectors with dot-product queries

Source: https://mathoverflow.net/questions/332991
Credit: @pankajarm

What is stated: the question asks for the fewest dot-product queries that pin down n unknown
unit vectors v_1, ..., v_n of R^d (no two identical), where a query names an index i and a query
vector and returns its dot product with v_i. The answer recorded is n * d, in two parts.
(1) n * d queries suffice: there are d query vectors for each index (q i l, l < d) such that any
two configurations v, v' with the same n * d answers are equal.
(2) Fewer never suffice for a generic configuration: take any plan asking k i queries q i l
(l < k i) about v_i with total sum of the k i less than n * d. Then there is an index i, a
proper linear subspace W of R^d and a linear isometry R of R^d such that EVERY configuration v
of pairwise distinct unit vectors with v_i outside W and no v_j (j different from i) equal to
R (v_i) admits a second configuration v' of pairwise distinct unit vectors, different from v,
that returns exactly the same answers to all queries of the plan.
Reading choices: R^d is EuclideanSpace ℝ (Fin d); the dot product is the real inner product;
a configuration is a map Fin n → R^d, pairwise distinct meaning injective. The asker's almost
surely is made deterministic: the excluded configurations are those with v_i in a proper subspace
or with some v_j equal to the isometric image R (v_i), which is a null set of configurations when
d is at least 2 (for d = 1 and n = 2 the exclusion is everything, correctly: two distinct unit
vectors of R^1 are found with one query). Query plans are non-adaptive: the query vectors and
the numbers k i are fixed in advance. Part (1) does not even need the unit-length information.
Asks left out: adaptive strategies (queries chosen after seeing earlier answers) and a
measure-theoretic formulation of almost surely are not treated; the count of solutions in the
asker's n = 3, d = 2 example is not restated.
How it is settled: proved in the proof file. (1) uses the standard basis as queries. (2) some
index has k i < d, so a nonzero w is orthogonal to all its query vectors; W is the hyperplane
orthogonal to w, R the reflection in W, and v' replaces v_i by R (v_i).
-/

namespace OMA.S_mo_332991

theorem main : ∀ (d n : ℕ),
    (∃ q : Fin n → Fin d → EuclideanSpace ℝ (Fin d),
      ∀ v v' : Fin n → EuclideanSpace ℝ (Fin d),
        (∀ i l, inner ℝ (q i l) (v' i) = inner ℝ (q i l) (v i)) → v' = v) ∧
    (∀ k : Fin n → ℕ, (∑ i, k i) < n * d →
      ∀ q : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin d),
      ∃ i : Fin n, ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin d)), W ≠ ⊤ ∧
      ∃ R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
        ∀ v : Fin n → EuclideanSpace ℝ (Fin d), (∀ j, ‖v j‖ = 1) → Function.Injective v →
          v i ∉ W → (∀ j, j ≠ i → v j ≠ R (v i)) →
          ∃ v' : Fin n → EuclideanSpace ℝ (Fin d), (∀ j, ‖v' j‖ = 1) ∧ Function.Injective v' ∧
            v' ≠ v ∧ ∀ j (l : Fin (k j)), inner ℝ (q j l) (v' j) = inner ℝ (q j l) (v j)) := by sorry

end OMA.S_mo_332991
