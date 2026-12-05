import Mathlib

/-!
# The Vandermonde determinant

The question asks for a Vandermonde-type closed form for products of `3 × 3` minors. Formalized here:
the closed form it is modelled on: the Vandermonde matrix of `v₀, …, vₙ₋₁` has determinant
`∏_{i < j} (vⱼ - vᵢ)`.

Source: https://mathoverflow.net/questions/500718
-/

namespace OMA.S_mo_500718

theorem main : ∀ (n : ℕ) (v : Fin n → ℂ),
    (Matrix.vandermonde v).det = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i) := by
  sorry

end OMA.S_mo_500718
