import Mathlib

/-!
# Openness of the integrability exponents of e^p for a nonpositive polynomial p

Source: https://mathoverflow.net/questions/244098
Credit: @max-otc

Claim: let p be a real polynomial on R^n of even degree at most n-2 with p ≤ 0 everywhere.
If ∫ |x|^s e^{p(x)} dx < ∞ for some s ≥ 0, then there is ε > 0 with ∫ |x|^(s+ε) e^{p(x)} dx < ∞.
Conventions: finiteness of the integral of a nonnegative continuous function is stated as
`Integrable` on `EuclideanSpace ℝ (Fin n)` with Lebesgue measure; 'degree at most n-2' is
written as `totalDegree + 2 ≤ n` to avoid truncated subtraction; the expected answer (yes) is stated.
-/

namespace OMA.S_mo_244098

/-- The weighted integrand `|x|^s * exp (p x)` on Euclidean space. -/
noncomputable def f {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x‖ ^ s * Real.exp (MvPolynomial.eval (fun i => x i) p)

theorem main : ∀ (n : ℕ) (p : MvPolynomial (Fin n) ℝ),
    Even p.totalDegree → p.totalDegree + 2 ≤ n →
    (∀ x : Fin n → ℝ, MvPolynomial.eval x p ≤ 0) →
    ∀ s : ℝ, 0 ≤ s → MeasureTheory.Integrable (f p s) →
    ∃ ε : ℝ, 0 < ε ∧ MeasureTheory.Integrable (f p (s + ε)) := by
  sorry

end OMA.S_mo_244098
