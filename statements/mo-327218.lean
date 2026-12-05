import Mathlib

namespace OMA.S_mo_327218

open Polynomial

/-- The shifted Jacobi polynomial in t = (x+1)/2, with the usual normalization at x=1. -/
noncomputable def jac (a b : ℝ) (n : ℕ) : Polynomial ℂ :=
  ∑ h ∈ Finset.range (n+1),
    C ((Ring.choose ((n:ℝ)+a) h * Ring.choose ((n:ℝ)+b) (n-h) : ℝ) : ℂ)
      * (X-1)^(n-h) * X^h

noncomputable def weighted (a b : ℝ) (F : Polynomial ℂ) : ℂ :=
  ∫ x : ℝ in (-1)..1, (((1-x)^a * (1+x)^b : ℝ) : ℂ) * F.eval (((x+1)/2 : ℝ) : ℂ)

noncomputable def gammaSum (a b : ℝ) (F : Polynomial ℂ) : ℂ :=
  (2 * (2:ℝ)^a * (2:ℝ)^b : ℝ) *
    ∑ k ∈ F.support, F.coeff k *
      (Complex.Gamma ((b:ℂ)+k+1) * Complex.Gamma ((a:ℂ)+1) /
        Complex.Gamma (((b:ℂ)+k+1)+((a:ℂ)+1)))

theorem main : ∀ (a b : ℝ), -1 < a → -1 < b → ∀ (n j : ℕ), 0 < j →
    let F := jac a b n * jac 0 0 (n+j)
    let G := jac a b n * (2 * X - 1)^(n+j)
    weighted a b F = gammaSum a b F ∧ weighted a b G = gammaSum a b G := by
  sorry

end OMA.S_mo_327218
