import Mathlib

/-!
# A tower of generators for `ℚ̄`

Source: https://mathoverflow.net/questions/218298
Credit: @petepp2

Question 1: does there exist a sequence `α₁, α₂, …` of algebraic numbers with degrees
`d₁, d₂, …` such that `dᵢ ∣ dᵢ₊₁`, `αᵢ = pᵢ(αᵢ₊₁)` for a polynomial `pᵢ ∈ ℚ[x]` of degree
`dᵢ₊₁ / dᵢ`, and `ℚ̄ = ⋃ᵢ ℚ(αᵢ)`? (Without the last condition, `αᵢ = 2^{1/2^i}`, `pᵢ = x²` works.)

We state the positive answer, in the algebraic closure of `ℚ`. The degree conditions are written
as `deg pᵢ · dᵢ = dᵢ₊₁`, which also gives `dᵢ ∣ dᵢ₊₁`.
-/

namespace OMA.S_mo_218298

/-- MathOverflow 218298, Question 1: there is such a tower of generators of `ℚ̄`. -/
theorem main : ∃ α : ℕ → AlgebraicClosure ℚ, ∃ P : ℕ → Polynomial ℚ,
    (∀ i, α i = Polynomial.aeval (α (i + 1)) (P i) ∧
      (P i).natDegree * (minpoly ℚ (α i)).natDegree = (minpoly ℚ (α (i + 1))).natDegree) ∧
    ∀ x : AlgebraicClosure ℚ, ∃ i, x ∈ IntermediateField.adjoin ℚ {α i} := by
  sorry

end OMA.S_mo_218298
