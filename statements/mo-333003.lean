import Mathlib

/-! # Isolating Real Roots of Polynomial–Exponential Function over Algebraic Numbers
Source: https://mathoverflow.net/questions/333003

We test whether global real-root isolation (a finite list of rational isolating
intervals covering all roots) is always possible. Algebraic numbers in the
question may be nonreal. Even the necessary existence of such a list fails,
not just a proposed algorithm to compute it. -/
namespace OMA.S_mo_333003

theorem main : ∀ (n : ℕ) (η : Fin n → ℂ) (f : Fin n → Polynomial ℂ),
    Function.Injective η → (∀ k, IsAlgebraic ℚ (η k)) →
    (∀ k j, IsAlgebraic ℚ ((f k).coeff j)) →
    let F : ℝ → ℂ := fun t => ∑ k, (f k).eval (t : ℂ) * Complex.exp (η k * (t : ℂ))
    (∃ t, F t ≠ 0) →
    ∃ intervals : Finset (ℚ × ℚ),
      (∀ x, F x = 0 → ∃ p ∈ intervals, (p.1 : ℝ) < x ∧ x < (p.2 : ℝ)) ∧
      (∀ p ∈ intervals, ∃! x : ℝ, F x = 0 ∧ (p.1 : ℝ) < x ∧ x < (p.2 : ℝ)) := by
  sorry

end OMA.S_mo_333003
