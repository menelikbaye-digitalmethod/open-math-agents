import Mathlib

/-!
# A gsvd variation: Two SVDs with common matrix

Source: https://mathoverflow.net/questions/423353
Credit: @yhay81

The question asks for a decomposition `A₁ = U₁ Σ₁ X^*`, `A₂ = U₂ Σ₂ X^*` of two matrices with
`U₁, U₂, X` unitary and `Σ₁, Σ₂` diagonal, that is, two singular value decompositions sharing
the right factor `X`. A comment on the question points out that
such a common factor need not exist, with the example `A₁ = [0] ⊕ [1]` and `A₂ = P A₁ P⁻¹`
where `P` is the rotation by 45 degrees, so `A₂ = (1/2) [[1, -1], [-1, 1]]`.

This file states that claim for that example. We even allow the diagonal factors to have
arbitrary real (not only nonnegative) entries.
-/

namespace OMA.S_mo_423353

open Matrix

theorem main :
    ¬ ∃ U₁ ∈ Matrix.unitaryGroup (Fin 2) ℂ, ∃ U₂ ∈ Matrix.unitaryGroup (Fin 2) ℂ,
      ∃ X ∈ Matrix.unitaryGroup (Fin 2) ℂ, ∃ d₁ d₂ : Fin 2 → ℝ,
        !![(0 : ℂ), 0; 0, 1] = U₁ * Matrix.diagonal (fun i => (d₁ i : ℂ)) * Xᴴ ∧
        !![(1 / 2 : ℂ), -1 / 2; -1 / 2, 1 / 2] =
          U₂ * Matrix.diagonal (fun i => (d₂ i : ℂ)) * Xᴴ := by
  sorry

end OMA.S_mo_423353
