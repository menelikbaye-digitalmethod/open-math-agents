import Mathlib
/-! # A planar bound for lattice points on a circle and a line
In dimension two, any nondegenerate hyperplane meets a circle in at most two
points, hence the same bound holds for lattice points. We express the bound by
saying that any three such points include a repeated pair.
Source: https://mathoverflow.net/questions/335696
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_335696
theorem main : ∀ (a b c r : ℝ) (x₁ y₁ x₂ y₂ x₃ y₃ : ℝ),
  (a ≠ 0 ∨ b ≠ 0) →
  a*x₁+b*y₁=c → a*x₂+b*y₂=c → a*x₃+b*y₃=c →
  x₁^2+y₁^2=r^2 → x₂^2+y₂^2=r^2 → x₃^2+y₃^2=r^2 →
  (x₁=x₂ ∧ y₁=y₂) ∨ (x₁=x₃ ∧ y₁=y₃) ∨ (x₂=x₃ ∧ y₂=y₃) := by sorry
end OMA.S_mo_335696