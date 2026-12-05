import Mathlib
/-! # Feynman rule in finite volume or at periodic boundary condition
https://mathoverflow.net/questions/370392

Counterexample in the constant (zero-momentum) state of the free periodic
Laplacian on a circle of circumference `2*L`. In the fundamental angle chart
`[-L,L)` the Born density is uniform; endpoint conventions do not affect the
integrals. The same state works for the free Neumann interval. We give all
equal-time position moments and the connected four-point correction. -/
namespace OMA.S_mo_370392
noncomputable def moment (L : ℝ) (n : ℕ) : ℝ := (∫ x : ℝ in -L..L, x^n) / (2*L)
theorem main : ∀ L : ℝ, 0 < L →
  (∀ n : ℕ, moment L n = (1 - (-1 : ℝ)^(n+1)) * L^n / (2*((n:ℝ)+1))) ∧
  moment L 1 = 0 ∧ moment L 4 - 3 * (moment L 2)^2 = -(2/15)*L^4 ∧
  moment L 4 ≠ 3 * (moment L 2)^2 := by sorry
end OMA.S_mo_370392
