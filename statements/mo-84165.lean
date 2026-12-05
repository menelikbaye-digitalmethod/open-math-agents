import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Complex.Basic

/-!
# The Fermat pencil of quintics with the sign written in the question

Source: https://mathoverflow.net/questions/84165, question body (the setup paragraph before
the question proper): for the pencil of quintics `z₀⁵ + ⋯ + z₄⁵ + 5ψ z₀z₁z₂z₃z₄ = 0` in
`ℙ⁴ × 𝔸¹`, "it is easy to check that this is smooth for `ψ⁵ ≠ 1`".

Conventions: the fibre `X_ψ` is the projective hypersurface in `ℙ⁴(ℂ)` cut out by the
homogeneous quintic `F_ψ = ∑ zᵢ⁵ + 5ψ ∏ zᵢ`. It is smooth when no nonzero `z ∈ ℂ⁵` is a
common zero of `F_ψ` and of its five partial derivatives (Mathlib's `MvPolynomial.pderiv`);
a point with homogeneous coordinates `z` is singular exactly when all of these vanish at `z`.

The statement is the claim as written, with the plus sign of the question: every fibre with
`ψ⁵ ≠ 1` is smooth. (The usual convention `∑ zᵢ⁵ - 5ψ ∏ zᵢ`, as in the comment on the
question, has singular fibres exactly at `ψ⁵ = 1`; with the plus sign they move to `ψ⁵ = -1`.
That corrected claim is not what is stated here.) The rest of the question, on constructing the
mirror family over `𝔸¹ ∖ {0, 1}`, is not stated.

Credit: @yhay81
-/

namespace OMA.S_mo_84165

open MvPolynomial

/-- The quintic `z₀⁵ + ⋯ + z₄⁵ + 5ψ z₀z₁z₂z₃z₄` of the question. -/
noncomputable def F (ψ : ℂ) : MvPolynomial (Fin 5) ℂ :=
  ∑ i, X i ^ 5 + C (5 * ψ) * ∏ i, X i

/-- For `ψ⁵ ≠ 1`, the projective quintic `F_ψ = 0` has no singular point: at every nonzero
zero `z` of `F_ψ` some partial derivative of `F_ψ` is nonzero. -/
theorem main : ∀ ψ : ℂ, ψ ^ 5 ≠ 1 → ∀ z : Fin 5 → ℂ, z ≠ 0 → eval z (F ψ) = 0 →
    ∃ i, eval z (pderiv i (F ψ)) ≠ 0 := by
  sorry

end OMA.S_mo_84165
