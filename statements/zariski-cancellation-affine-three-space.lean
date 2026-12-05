import Mathlib

/-!
# Zariski cancellation problem for affine 3-space over ℂ

Source: catalogue entry `zariski-cancellation-affine-three-space` (Literature). Background:
cancellation holds for `𝔸¹` (Abhyankar–Eakin–Heinzer) and `𝔸²` (Fujita, Miyanishi–Sugie) in
characteristic 0, and fails in positive characteristic in every dimension `≥ 3` (N. Gupta,
Invent. Math. 195 (2014)).
Credit: @sirrenderstudios

Question (Zariski cancellation problem in dimension 3): if `A` is a commutative `ℂ`-algebra such
that the polynomial ring `A[T]` is isomorphic to `ℂ[x₁, x₂, x₃, x₄]`, must `A` be isomorphic to
`ℂ[x₁, x₂, x₃]`? Equivalently: if `X × 𝔸¹ ≅ 𝔸⁴` for an affine variety `X` over `ℂ`, is
`X ≅ 𝔸³`? The statement below is the affirmative answer.

Conventions:
* `A[T]` is `Polynomial A`, a `ℂ`-algebra through `A`; `ℂ[x₁, …, x_d]` is
  `MvPolynomial (Fin d) ℂ`.
* Isomorphisms are `ℂ`-algebra isomorphisms (`≃ₐ[ℂ]`). Any such `A` is automatically a finitely
  generated domain (a retract of a polynomial ring), so no extra hypotheses on `A` are imposed.
-/

namespace OMA.S_zariski_cancellation_affine_three_space

/-- Zariski cancellation for `𝔸³` over `ℂ`: if `A[T] ≅ ℂ[x₁, x₂, x₃, x₄]` as `ℂ`-algebras, then
`A ≅ ℂ[x₁, x₂, x₃]`. -/
theorem main :
    ∀ (A : Type) [CommRing A] [Algebra ℂ A],
      Nonempty (Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ) →
        Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin 3) ℂ) := by
  sorry

end OMA.S_zariski_cancellation_affine_three_space
