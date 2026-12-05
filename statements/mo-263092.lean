import Mathlib

/-!
# Does the reciprocal of a polynomial define a tempered distribution when it is locally integrable?

Source: https://mathoverflow.net/questions/263092
Credit: Sudharsan Rajendiran

Let `P` be a complex polynomial in `n` variables and let `H : ℝⁿ → ℂ` be `1 / P(x)` off the real zero
set `Z` of `P` and `0` on `Z`. The question asks: if `H` is locally integrable, does the distribution
`T(φ) = ∫ H φ` (defined on compactly supported smooth test functions) extend to a continuous linear
functional on the Schwartz space? The asker writes that they guess the answer is positive; we state
that positive answer.

Formalisation conventions:
* `ℝⁿ` is `EuclideanSpace ℝ (Fin n)` with Lebesgue measure, and `P : MvPolynomial (Fin n) ℂ` is
  evaluated at the real point `x` (coordinates cast to `ℂ`).
* Compactly supported smooth test functions are exactly the Schwartz functions with compact support,
  so extending `T` means: there is a continuous `ℂ`-linear functional `L` on `𝓢(ℝⁿ, ℂ)` with
  `L φ = ∫ H φ` for every Schwartz function `φ` with compact support.
-/

namespace OMA.S_mo_263092

/-- The function `H` of the question: `1 / P(x)` where `P(x) ≠ 0`, and `0` on the real zero set. -/
noncomputable def recipPoly (n : ℕ) (P : MvPolynomial (Fin n) ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  if MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) P = 0 then 0
  else (MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) P)⁻¹

theorem main :
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℂ),
      MeasureTheory.LocallyIntegrable (recipPoly n P) →
      ∃ L : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ →L[ℂ] ℂ,
        ∀ φ : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ, HasCompactSupport (⇑φ) →
          L φ = ∫ x, recipPoly n P x * φ x := by
  sorry

end OMA.S_mo_263092
