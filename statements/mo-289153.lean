import Mathlib

/-!
# A complex square matrix is similar to its transpose

Source: https://mathoverflow.net/questions/289153

The question sets out to prove, by a density argument, that every square matrix `M` over `ℂ`
is similar to its transpose: there is an invertible `P` with `P M P⁻¹ = Mᵀ`. We state that
result: for every `n` and every `M : Matrix (Fin n) (Fin n) ℂ` there is an invertible matrix `P`
with `P * M * P⁻¹ = Mᵀ`.
-/

namespace OMA.S_mo_289153

theorem main : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ),
    ∃ P : Matrix (Fin n) (Fin n) ℂ, IsUnit P ∧ P * M * P⁻¹ = M.transpose := by
  sorry

end OMA.S_mo_289153
