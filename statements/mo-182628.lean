import Mathlib

namespace OMA.S_mo_182628

open Polynomial

/-- Polynomial integration against log(1/x) on the unit interval, in monomial coordinates. -/
noncomputable def moment : Polynomial ℝ →ₗ[ℝ] ℝ :=
  Polynomial.lsum (fun j => (((j : ℝ) + 1) ^ 2)⁻¹ • LinearMap.id)

noncomputable def diagonal (q : Polynomial ℝ) : ℝ := moment ((X * q) * q)

noncomputable def recurrenceRemainder (s : Polynomial ℝ × Polynomial ℝ) : Polynomial ℝ :=
  X * s.2 - diagonal s.2 • s.2 - s.1

noncomputable def offDiagonal (s : Polynomial ℝ × Polynomial ℝ) : ℝ :=
  Real.sqrt (moment (recurrenceRemainder s * recurrenceRemainder s))

/-- The state consists of the previous recurrence term and the current normalized polynomial. -/
noncomputable def polynomials : ℕ → Polynomial ℝ × Polynomial ℝ
  | 0 => (0, 1)
  | n + 1 =>
    let s := polynomials n
    (offDiagonal s • s.2, (offDiagonal s)⁻¹ • recurrenceRemainder s)

theorem main : ∀ (p : ℕ → Polynomial ℝ) (a b : ℕ → ℝ),
    p 0 = 1 → b 0 = 0 → (∀ n, 0 < b (n + 1)) →
    (∀ n m, moment (p n * p m) = if n = m then 1 else 0) →
    (∀ n, X * p n = b (n + 1) • p (n + 1) + a n • p n + b n • p (n - 1)) →
    ∀ n, a n = diagonal (polynomials n).2 ∧ b (n + 1) = offDiagonal (polynomials n) := by sorry

end OMA.S_mo_182628
