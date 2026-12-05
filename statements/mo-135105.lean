import Mathlib

/-!
# Interpolation with the derivative of a rational fraction

Source: https://mathoverflow.net/questions/135105
-- Credit: @max-otc

Let `P`, `Q` be coprime complex polynomials and `A`, `B` coprime polynomials with
`A / B = (P / Q)'`. Let `z_0, ..., z_n` (`n = deg A`) be distinct complex numbers that are
not roots of `Q`. The asker wants: for every perturbation `ã_i` of the values
`(P/Q)'(z_i)`, there exist `P̃`, `Q̃` close to `P`, `Q` (same degrees, close in the
coefficient space) with `(P̃/Q̃)'(z_i) = ã_i`. Alexandre Eremenko's comment says this
interpolation problem does not always have a solution.

Claim formalised (the asker's hoped-for local solvability): for every `ε > 0` there is
`δ > 0` such that whenever `∑ |ã_i - (P/Q)'(z_i)| < δ`, there are `P̃`, `Q̃` with
`deg P̃ = deg P`, `deg Q̃ = deg Q`, all coefficients within `ε` of those of `P`, `Q`, no
`z_i` a root of `Q̃`, and `(P̃/Q̃)'(z_i) = ã_i` for all `i`.

Conventions: `(P/Q)' = (P'Q - PQ') / Q^2`; the relation `A/B = (P/Q)'` is expressed as
`A * Q^2 = (P'Q - PQ') * B` with `B ≠ 0`.
-/

namespace OMA.S_mo_135105

open Polynomial

theorem main :
    ∀ (P Q A B : ℂ[X]), IsCoprime P Q → Q ≠ 0 → IsCoprime A B → B ≠ 0 →
      A * Q ^ 2 = (derivative P * Q - P * derivative Q) * B →
      ∀ z : Fin (A.natDegree + 1) → ℂ, Function.Injective z →
        (∀ i, Q.eval (z i) ≠ 0) →
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ a : Fin (A.natDegree + 1) → ℂ,
            ∑ i, ‖a i - (derivative P * Q - P * derivative Q).eval (z i) / (Q.eval (z i)) ^ 2‖ < δ →
            ∃ P₁ Q₁ : ℂ[X], Q₁ ≠ 0 ∧ P₁.natDegree = P.natDegree ∧ Q₁.natDegree = Q.natDegree ∧
              (∀ j, ‖P₁.coeff j - P.coeff j‖ < ε) ∧ (∀ j, ‖Q₁.coeff j - Q.coeff j‖ < ε) ∧
              ∀ i, Q₁.eval (z i) ≠ 0 ∧
                (derivative P₁ * Q₁ - P₁ * derivative Q₁).eval (z i) / (Q₁.eval (z i)) ^ 2 = a i := by
  sorry

end OMA.S_mo_135105
