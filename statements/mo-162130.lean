import Mathlib

/-!
# MO 162130: rotating two bases so that they have the same angles

Source: https://mathoverflow.net/questions/162130
Credit: @antonumias24-tech

The question. Given two coordinate systems (bases) `a'₁, …, a'ₙ` and `b'₁, …, b'ₙ` of `n`-dimensional
Euclidean space, is there a matrix `O ∈ SO(n)` such that, with `aᵢ = ∑ⱼ Oᵢⱼ a'ⱼ` and
`bᵢ = ∑ⱼ Oᵢⱼ b'ⱼ`, the angle between `aᵢ` and `aⱼ` equals the angle between `bᵢ` and `bⱼ` for all
`i, j`? The asker knows the answer is yes for `n = 2` (intermediate value theorem) and asks about
general `n`.

Translation choices.
* We state the geometric form of the question (the algebraic form in the question, with the matrices of
  the bases, is a restatement of it). The space is `EuclideanSpace ℝ (Fin n)`. A coordinate system is a
  linearly independent family `a' : Fin n → EuclideanSpace ℝ (Fin n)` (not necessarily normalized).
* `O ∈ SO(n)` is `O ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ`, and the new vectors are
  `aᵢ = ∑ⱼ Oᵢⱼ • a'ⱼ`.
* The angle is `InnerProductGeometry.angle`, the unoriented angle in `[0, π]`.
* `main` states the positive answer for every `n`.
-/

namespace OMA.S_mo_162130

open InnerProductGeometry

/-- For any two bases `a'`, `b'` of `ℝⁿ` there is `O ∈ SO(n)` such that the rotated families
`aᵢ = ∑ⱼ Oᵢⱼ a'ⱼ` and `bᵢ = ∑ⱼ Oᵢⱼ b'ⱼ` have the same pairwise angles. -/
theorem main : ∀ (n : ℕ) (a' b' : Fin n → EuclideanSpace ℝ (Fin n)),
    LinearIndependent ℝ a' → LinearIndependent ℝ b' →
    ∃ O ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ i j : Fin n,
      angle (∑ k, O i k • a' k) (∑ k, O j k • a' k) =
        angle (∑ k, O i k • b' k) (∑ k, O j k • b' k) := by
  sorry

end OMA.S_mo_162130
