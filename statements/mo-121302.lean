import Mathlib

namespace OMA.S_mo_121302

/-- Coefficient-only amplification bound for the first `n` steps. -/
noncomputable def gain (A B C : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range n, max 1 (|A k| + |B k| + |C k|)

/-- Perturbation analysis for three term recurrences.
Source: https://mathoverflow.net/questions/121302
For the Jacobi recurrence, and any recurrence of the displayed form, allow
independent relative perturbations bounded by `ε`, including initial data.
The pointwise bound is uniform on `[-1,1]`; the integral bounds the squared
unweighted L² error. Recurrence indices start with the step to degree 2. -/
theorem main :
    ∀ (A B C At Bt Ct : ℕ → ℝ) (g₀ g₁ a₁ gt₀ gt₁ at₁ ε : ℝ)
      (J Jt : ℕ → ℝ → ℝ),
    0 ≤ ε →
    (∀ k, |At k - A k| ≤ ε * |A k| ∧ |Bt k - B k| ≤ ε * |B k| ∧
      |Ct k - C k| ≤ ε * |C k|) →
    |gt₀ - g₀| ≤ ε * |g₀| → |gt₁ - g₁| ≤ ε * |g₁| → |at₁ - a₁| ≤ ε * |a₁| →
    (∀ x, J 0 x = g₀ ∧ J 1 x = g₁ * x + a₁ ∧
      Jt 0 x = gt₀ ∧ Jt 1 x = gt₁ * x + at₁) →
    (∀ k x, J (k + 2) x = (A k + B k * x) * J (k + 1) x + C k * J k x) →
    (∀ k x, Jt (k + 2) x = (At k + Bt k * x) * Jt (k + 1) x + Ct k * Jt k x) →
    ∀ n, let E := ((1 + ε) ^ (n + 1) - 1) *
      (max |g₀| (|g₁| + |a₁|) * gain A B C n)
    (∀ x, x ∈ Set.Icc (-1 : ℝ) 1 → max |J n x - Jt n x| |J (n + 1) x - Jt (n + 1) x| ≤ E) ∧
      (∀ m : ℕ, (m = n ∨ m = n + 1) →
        (∫ x in (-1 : ℝ)..1, (J m x - Jt m x)^2) ≤ 2 * E^2) := by sorry

end OMA.S_mo_121302
