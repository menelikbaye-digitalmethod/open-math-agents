import Mathlib

/-! # Polarization of symplectic manifold
Source: https://mathoverflow.net/questions/376238 -/
namespace OMA.S_mo_376238

/-- Position (or momentum) coordinates in the flat model. -/
abbrev Coord (n : ℕ) := Fin n → ℝ

/-- The complexified tangent fiber of the flat phase space. -/
abbrev Fiber (n : ℕ) := (Fin n → ℂ) × (Fin n → ℂ)

/-- The complex bilinear extension of `∑ dqᵢ ∧ dpᵢ`. -/
def omega {n : ℕ} (v w : Fiber n) : ℂ :=
  ∑ i, (v.1 i * w.2 i - v.2 i * w.1 i)

/-- In flat phase space, the vertical distribution is Lagrangian and its leaves
are the momentum fibers. In the trivial prequantum line with connection
potential `∑ pᵢ dqᵢ` (up to an overall sign or scalar), covariant derivatives
along a momentum fiber are ordinary derivatives. Polarized differentiable
sections are exactly pullbacks of differentiable position wavefunctions. -/
theorem main : ∀ n : ℕ,
    (∀ v : Fiber n, (∀ b : Fin n → ℂ, omega v (0, b) = 0) ↔ v.1 = 0) ∧
    (∀ s : Coord n × Coord n → ℂ, Differentiable ℝ s →
      ((∀ (q p b : Coord n), deriv (fun t : ℝ => s (q, p + t • b)) 0 = 0) ↔
        ∃! ψ : Coord n → ℂ, Differentiable ℝ ψ ∧ ∀ q p, s (q, p) = ψ q)) := by
  sorry

end OMA.S_mo_376238
