import Mathlib

/-!
# MathOverflow 295376: Dirichlet series associated with polynomials

Source: https://mathoverflow.net/questions/295376
Credit: @YevhenDiachenko0

First question of the post: for polynomials P_n(x) = ∏_{j=1}^k (x + δ_j^n) (n = 1, 2, ...) with
real coefficients, Re δ_j^n > -1 and |δ_j^n| < M for all n, j, is Z(s) = ∑_{n ≥ 1} P_n(n)^(-s)
holomorphic for Re s > 1/k, with an analytic continuation to the whole plane whose only possible
poles are at the points j/k, j = 1, 0, -1, -2, ...?
Conventions: δ is indexed by n : ℕ (the value at n = 0 is unused), P_n(n)^s is the principal
complex power (P_n(n) is a positive real under the hypotheses). "Continuation with poles only in
the set" is weakened to: some F : ℂ → ℂ is complex differentiable off the set
{j/k : j ∈ ℤ, j ≤ 1} and agrees with Z on Re s > 1/k. This set also contains the non-positive
integers, so the statement is implied by every reading of the post's pole condition.
-/

namespace OMA.S_mo_295376
open Complex

/-- `P_n(n) = ∏_j (n + δ_j^n)`. -/
noncomputable def Pval (k : ℕ) (δ : ℕ → Fin k → ℂ) (n : ℕ) : ℂ := ∏ j, ((n : ℂ) + δ n j)

/-- `Z(s) = ∑_{n ≥ 1} 1 / P_n(n)^s` (principal complex power). -/
noncomputable def Z (k : ℕ) (δ : ℕ → Fin k → ℂ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, 1 / (Pval k δ (n + 1)) ^ s

/-- The allowed pole set `{j/k : j ∈ ℤ, j ≤ 1}`. -/
def poleSet (k : ℕ) : Set ℂ := {s | ∃ j : ℤ, j ≤ 1 ∧ s = (j : ℂ) / k}

theorem main : ∀ (k : ℕ), 1 ≤ k → ∀ δ : ℕ → Fin k → ℂ,
    (∀ n i, ((∏ j, (Polynomial.X + Polynomial.C (δ n j))).coeff i).im = 0) →
    (∀ n j, -1 < (δ n j).re) →
    (∃ M : ℝ, 0 < M ∧ ∀ n j, ‖δ n j‖ < M) →
    DifferentiableOn ℂ (Z k δ) {s | 1 / (k : ℝ) < s.re} ∧
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (poleSet k)ᶜ ∧
      ∀ s : ℂ, 1 / (k : ℝ) < s.re → F s = Z k δ s := by
  sorry

end OMA.S_mo_295376
