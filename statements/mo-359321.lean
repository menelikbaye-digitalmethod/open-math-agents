import Mathlib
namespace OMA.S_mo_359321

/-- Calculate the Jacobian of a particular diffeomorphism of parallelizable manifold onto itself.
https://mathoverflow.net/questions/359321

Counterexample on the standard Euclidean plane, written in Cartesian coordinates.
The two smooth fields below have Euclidean norm one and dot product zero, so
an orthonormal frame is present. Euclidean geodesics are `p + t • v`; the
endpoint identity below uses velocity `sqrt 2 • e₁ p` and time `1 / sqrt 2`.
We compute its Jacobian and prove there is no differentiable inverse. -/
theorem main :
    ∃ (e₁ e₂ φ : ℝ × ℝ → ℝ × ℝ),
      ContDiff ℝ ⊤ e₁ ∧
      ContDiff ℝ ⊤ e₂ ∧
      (∀ p, (e₁ p).1 ^ 2 + (e₁ p).2 ^ 2 = 1 ∧
        (e₂ p).1 ^ 2 + (e₂ p).2 ^ 2 = 1 ∧
        (e₁ p).1 * (e₂ p).1 + (e₁ p).2 * (e₂ p).2 = 0) ∧
      (∀ p, φ p = p + (1 / Real.sqrt 2) • (Real.sqrt 2 • e₁ p)) ∧
      (∀ p u, fderiv ℝ φ p u =
        ((1 - Real.sin p.1) * u.1, u.2 + Real.cos p.1 * u.1)) ∧
      (∀ p : ℝ × ℝ, Matrix.det (!![1 - Real.sin p.1, 0; Real.cos p.1, 1] : Matrix (Fin 2) (Fin 2) ℝ) = 1 - Real.sin p.1) ∧
      ¬ ∃ ψ : ℝ × ℝ → ℝ × ℝ, Differentiable ℝ ψ ∧ Function.LeftInverse ψ φ := by
  sorry
end OMA.S_mo_359321
