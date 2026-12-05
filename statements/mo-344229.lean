import Mathlib

/-!
# Is this function embeddable in Euclidean space?

Source: https://mathoverflow.net/questions/344229
Credit: @marcusbuffett

Question (MathOverflow 344229). Let `X = {v_1, …, v_n}` be a set of nonzero vectors with
nonnegative entries that are pairwise linearly independent, and define on `X`
`d(v, w) = 1 - 2 ⟨v, w⟩³ / (|v|² |w|² (|v|² + |w|²))`.
Is `d` embeddable in Euclidean space, i.e. is there a map `φ : X → ℝ^N` for some `N` with
`|φ(v_i) - φ(v_j)| = d(v_i, v_j)` for all `i, j`?

`main` states the claim, for every dimension `m` of the vectors and every such family.

Conventions:
* The vectors are `v i : Fin m → ℝ`, with the standard inner product `⟨v, w⟩ = ∑ k, v k * w k`
  and `|v|² = ∑ k, v k ^ 2`.
* Pairwise linear independence: for `i ≠ j` the pair `v i, v j` is linearly independent over
  `ℝ` (this also makes the `v i` distinct and nonzero).
* The target is `EuclideanSpace ℝ (Fin N)` with its Euclidean norm.
-/

namespace OMA.S_mo_344229

/-- The standard inner product on `ℝ^m`. -/
def ip {m : ℕ} (v w : Fin m → ℝ) : ℝ := ∑ k, v k * w k

/-- The function `d(v, w) = 1 - 2 ⟨v, w⟩³ / (|v|² |w|² (|v|² + |w|²))`. -/
noncomputable def d {m : ℕ} (v w : Fin m → ℝ) : ℝ :=
  1 - 2 * ip v w ^ 3 / (ip v v * ip w w * (ip v v + ip w w))

/-- For every family of nonzero, entrywise nonnegative, pairwise linearly independent vectors,
`d` is realized by distances in some Euclidean space. -/
theorem main : ∀ (m n : ℕ) (v : Fin n → Fin m → ℝ),
    (∀ i, v i ≠ 0) → (∀ i k, 0 ≤ v i k) →
    (∀ i j, i ≠ j → LinearIndependent ℝ ![v i, v j]) →
    ∃ N : ℕ, ∃ φ : Fin n → EuclideanSpace ℝ (Fin N),
      ∀ i j, ‖φ i - φ j‖ = d (v i) (v j) := by
  sorry

end OMA.S_mo_344229
