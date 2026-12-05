import Mathlib
/-! # Holomorphic natural bundles and operators
https://mathoverflow.net/questions/223284

Negative answer to the finite-order Peetre question, already for the trivial line bundle on the complex line. -/
namespace OMA.S_mo_223284
open Set Filter Topology
theorem main : ∃ D : (ℂ → ℂ) → ℂ → ℂ,
    (∀ U : Set ℂ, IsOpen U → ∀ f, DifferentiableOn ℂ f U → DifferentiableOn ℂ (D f) U) ∧
    (∀ f g z, f =ᶠ[𝓝 z] g → D f z = D g z) ∧
    (∀ U : Set ℂ, IsOpen U → ∀ f g, DifferentiableOn ℂ f U → DifferentiableOn ℂ g U →
      ∀ a : ℂ, ∀ z ∈ U, D (fun w => a * f w + g w) z = a * D f z + D g z) ∧
    ∀ k : ℕ, ∃ f g : ℂ → ℂ, Differentiable ℂ f ∧ Differentiable ℂ g ∧
      (∀ j ≤ k, iteratedDeriv j f 0 = iteratedDeriv j g 0) ∧ D f 0 ≠ D g 0 := by sorry
end OMA.S_mo_223284
