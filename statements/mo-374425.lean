import Mathlib

/-!
# Exponential lower bound for an iterated regularised non-self-adjoint lattice operator

Source: https://mathoverflow.net/questions/374425
Credit: Sudharsan Rajendiran

MathOverflow 374425 considers, for `u : ℤ² → ℂ`, the operator
`(Δu)(n) = u(n₁+1,n₂) - u(n₁-1,n₂) + i (u(n₁,n₂+1) - u(n₁,n₂-1))`, its adjoint
`(Δ*u)(n) = u(n₁-1,n₂) - u(n₁+1,n₂) - i (u(n₁,n₂+1) - u(n₁,n₂-1))`, and the regularisation
`(Tu)(n) = u(n) / (|n| + 1)`. The asker asks whether one can show that there is `λ > 0` with
`β(k) = ‖(T Δ* T Δ)^k δ₀‖ ≥ λ^k`, with the `ℓ²` norm and `δ₀` the indicator of the origin. The
question has no answers; we state the positive answer that the asker seeks (a numerical
computation of the first 25 iterates gives `β(k)^(1/k)` between about 0.89 and 1.32, consistent
with it).

Conventions: `|n|` is the Euclidean norm `√(n₁² + n₂²)`; `k` ranges over all natural numbers
(for `k = 0` the bound reads `1 ≥ 1`). The iterates of `δ₀` are finitely supported, so the `ℓ²`
norm is the square root of a sum with finitely many nonzero terms, written as a `tsum`.
-/

namespace OMA.S_mo_374425

/-- The operator `Δ`. -/
noncomputable def lap (u : ℤ × ℤ → ℂ) (n : ℤ × ℤ) : ℂ :=
  u (n.1 + 1, n.2) - u (n.1 - 1, n.2) + Complex.I * (u (n.1, n.2 + 1) - u (n.1, n.2 - 1))

/-- The adjoint operator `Δ*`. -/
noncomputable def lapAdj (u : ℤ × ℤ → ℂ) (n : ℤ × ℤ) : ℂ :=
  u (n.1 - 1, n.2) - u (n.1 + 1, n.2) - Complex.I * (u (n.1, n.2 + 1) - u (n.1, n.2 - 1))

/-- The regularisation `(Tu)(n) = u(n) / (|n| + 1)`. -/
noncomputable def reg (u : ℤ × ℤ → ℂ) (n : ℤ × ℤ) : ℂ :=
  u n / ((Real.sqrt ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) + 1 : ℝ) : ℂ)

/-- The indicator of the origin. -/
noncomputable def delta0 (n : ℤ × ℤ) : ℂ :=
  if n = (0, 0) then 1 else 0

/-- The `ℓ²` norm. -/
noncomputable def l2norm (u : ℤ × ℤ → ℂ) : ℝ :=
  Real.sqrt (∑' n, ‖u n‖ ^ 2)

/-- `β(k) = ‖(T Δ* T Δ)^k δ₀‖`. -/
noncomputable def beta (k : ℕ) : ℝ :=
  l2norm ((fun u => reg (lapAdj (reg (lap u))))^[k] delta0)

theorem main : ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c ^ k ≤ beta k := by
  sorry

end OMA.S_mo_374425
