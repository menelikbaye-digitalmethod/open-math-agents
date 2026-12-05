import Mathlib

/-!
# Set of unit vectors such that among any three there is an orthogonal pair

Source: https://mathoverflow.net/questions/401834

Problem 8 of IMC 2021: if `v_1, …, v_N` are distinct unit vectors in `ℝ^n` such that among any
three of them some two are orthogonal, then `N ≤ 2n`, and `N = 2n` is attained by the union of
two disjoint orthonormal bases. For a system with `N = 2n` the question asks: is it true that
the vectors form two disjoint orthonormal bases?

That claim is stated here: every family of `2n` distinct unit vectors in `ℝ^n` in which some two
of any three (with distinct indices) are orthogonal splits into two sets of `n` pairwise
orthogonal vectors.
-/

namespace OMA.S_mo_401834

/-- Among any three vectors of the family with distinct indices, some two are orthogonal. -/
def OrthogonalPairInTriples {n N : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i j k : Fin N, i ≠ j → j ≠ k → i ≠ k →
    inner ℝ (v i) (v j) = 0 ∨ inner ℝ (v j) (v k) = 0 ∨ inner ℝ (v i) (v k) = 0

/-- The family splits into two disjoint sets of `n` pairwise orthogonal vectors (for unit
vectors in `ℝ^n`, two disjoint orthonormal bases). -/
def TwoOrthonormalBases {n N : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ S : Finset (Fin N), S.card = n ∧
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → inner ℝ (v i) (v j) = 0) ∧
    (∀ i ∉ S, ∀ j ∉ S, i ≠ j → inner ℝ (v i) (v j) = 0)

theorem main :
    ∀ n : ℕ, ∀ v : Fin (2 * n) → EuclideanSpace ℝ (Fin n), Function.Injective v →
      (∀ i, ‖v i‖ = 1) → OrthogonalPairInTriples v → TwoOrthonormalBases v := by
  sorry

end OMA.S_mo_401834
