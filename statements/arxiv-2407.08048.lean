import Mathlib

namespace OMA.S_arxiv_2407_08048

open Matrix

/-- The subfield of ℂ generated over ℚ by traces of ordered triple products. -/
noncomputable def tripleProductField {d I : Type} [Fintype d]
    (P : I → Matrix d d ℂ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {z | ∃ i j k, trace (P i * P j * P k) = z}

/--
Gene S. Kopp and Jeffrey C. Lagarias, *SIC-POVMs and orders of real quadratic
fields*, arXiv:2407.08048v4, Proposition 3.4 (https://arxiv.org/abs/2407.08048).

The triple product field of a line SIC is invariant under extended unitary
conjugation. In its projector representation a conjugate-linear unitary
also transposes the Hermitian projectors. The two trace identities hold
for arbitrary families of matrices, encompassing the SIC projectors.
-/
theorem main : ∀ (d I : Type) [Fintype d] [DecidableEq d]
    (P : I → Matrix d d ℂ) (U : Matrix d d ℂ), U ∈ unitary (Matrix d d ℂ) →
    tripleProductField (fun i => star U * P i * U) = tripleProductField P ∧
    tripleProductField (fun i => star U * (P i)ᵀ * U) = tripleProductField P := by sorry

end OMA.S_arxiv_2407_08048
