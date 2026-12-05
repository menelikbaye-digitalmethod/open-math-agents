import Mathlib

/-! # Transforming the Dirac Operator on S¹
Source: https://mathoverflow.net/questions/116306

Here `t` is the lift of the base angle to the real line: adding `2π`
represents the nontrivial deck transformation of the connected spin cover.
The two functions of `x` lift inverse stereographic charts centered at
`-i` and `i`; their transition is `x ↦ 1/x`.
-/
namespace OMA.S_mo_116306

theorem main : ∀ (f : ℝ → ℂ), Differentiable ℝ f →
    (∀ t : ℝ, f (t + 2 * Real.pi) = -f t) →
    let a : ℝ → ℝ := fun x => 2 * Real.arctan x - Real.pi / 2
    let b : ℝ → ℝ := fun x => Real.pi / 2 - 2 * Real.arctan x
    let D : (ℝ → ℂ) → ℝ → ℂ := fun g t => -Complex.I * deriv g t
    (∀ t, D f (t + 2 * Real.pi) = -D f t) ∧
    (∀ x, D f (a x) = -Complex.I * ((1 + (x : ℂ)^2) / 2) * deriv (f ∘ a) x) ∧
    (∀ x, D f (b x) = Complex.I * ((1 + (x : ℂ)^2) / 2) * deriv (f ∘ b) x) ∧
    (∀ x > 0, (f ∘ a) (1/x) = (f ∘ b) x ∧ (D f ∘ a) (1/x) = (D f ∘ b) x) ∧
    (∀ x < 0, (f ∘ a) (1/x) = -(f ∘ b) x ∧ (D f ∘ a) (1/x) = -(D f ∘ b) x) := by sorry
end OMA.S_mo_116306
