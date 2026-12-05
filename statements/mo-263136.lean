import Mathlib

/-!
# Can a weaker version of the Hausdorff paradox be proved without AC?

Source: https://mathoverflow.net/questions/263136
Credit: @faddat

The question asks two things. The first: is it a theorem of ZF + Dependent Choice that there
exist a non-empty set `A ⊂ S^2` and rotations `R, R'` of `S^2` such that `R(A)` is disjoint from
`A` and `R'(A) = A ∪ R(A)`? The second, formalised here: Is it, at least, a theorem of
ZF + Dependent Choice that there exists a non-empty set `A ⊂ S^2` and a rotation
`R : S^2 → S^2` such that `A ⊊ R(A)`?

Formalisation choices.
* This file states the SECOND (weaker) question only: the existence of a non-empty subset `A` of
  the unit sphere and a rotation `R` with `A` a proper subset of `R(A)`.
* `S^2` is the unit sphere of `ℝ^3`, i.e. the vectors `x : Fin 3 → ℝ` with `∑ i, x i ^ 2 = 1`.
* A rotation is the map `x ↦ R.mulVec x` for a real `3 × 3` matrix `R` that is orthogonal
  (`R * Rᵀ = 1`) and has determinant `1`, i.e. an element of `SO(3)`.
* `A ⊂ R.mulVec '' A` is strict inclusion of sets (`A ⊆ R(A)` and not `R(A) ⊆ A`).
* The metamathematical part of the question (provability in ZF + DC rather than in ZFC) cannot be
  expressed as a Lean proposition, because Lean's logic includes choice. What is stated is the
  existence statement itself. The witness used in the accompanying proof is completely explicit
  (the forward orbit of one point under one rotation of infinite order), so the argument makes no
  use of choice. The answer on MathOverflow settles the second question positively as well, by a
  different explicit construction inside a free subgroup of `SO(3)`.
-/

namespace OMA.S_mo_263136

/-- There is a non-empty subset `A` of the unit sphere of `ℝ^3` and a rotation `R` in `SO(3)`
such that `A` is a proper subset of `R(A)`. -/
theorem main : ∃ (A : Set (Fin 3 → ℝ)) (R : Matrix (Fin 3) (Fin 3) ℝ),
    A.Nonempty ∧ (∀ x ∈ A, ∑ i, x i ^ 2 = 1) ∧ R * R.transpose = 1 ∧ R.det = 1 ∧
    A ⊂ R.mulVec '' A := by
  sorry

end OMA.S_mo_263136
