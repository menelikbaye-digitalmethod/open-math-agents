import Mathlib
/-! # Non-trivial line bundle on the product of two punctured planes
https://mathoverflow.net/questions/414559

Explicit factor-of-automorphy presentation on the exponential covering `(u,v) ↦ (exp u, exp v)`. The cocycle is holomorphic, invertible, and admits no continuous nowhere-zero equivariant frame.
-/
namespace OMA.S_mo_414559
noncomputable def P : ℂ := 2 * Real.pi * Complex.I
noncomputable def shift (a : ℤ × ℤ) (z : ℂ × ℂ) : ℂ × ℂ := (z.1 + a.1 * P, z.2 + a.2 * P)
noncomputable def factor (a : ℤ × ℤ) (z : ℂ × ℂ) : ℂ := Complex.exp (a.1 * z.2)
theorem main : (∀ a, Differentiable ℂ (factor a) ∧ ∀ z, factor a z ≠ 0) ∧
    (∀ a b z, factor (a+b) z = factor a (shift b z) * factor b z) ∧
    ¬ ∃ f : ℂ × ℂ → ℂ, Continuous f ∧ (∀ z, f z ≠ 0) ∧ ∀ a z, f (shift a z) = factor a z * f z := by sorry
end OMA.S_mo_414559
