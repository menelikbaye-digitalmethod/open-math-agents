import Mathlib

/-! # Specify the embedding of Lie groups (via the representation map) precisely as the embedding of two differentiable manifolds
https://mathoverflow.net/questions/401944
-/
namespace OMA.S_mo_401944

/-- On the additive Lie groups ℝ and ℝ² take the complex line representations by scalar multiplication by `exp(x)` and `exp(p.1)`. Both are irreducible (the complex line has no proper nonzero complex subspace). Even their exact restriction formula and a common smooth left inverse do not determine the embedded subgroup. -/
theorem main :
    ∃ f g : ℝ →+ ℝ × ℝ,
      ContDiff ℝ ⊤ f ∧ ContDiff ℝ ⊤ g ∧
      Function.LeftInverse Prod.fst f ∧ Function.LeftInverse Prod.fst g ∧
      (∀ p : Submodule ℂ ℂ, p = ⊥ ∨ p = ⊤) ∧
      (∀ (x : ℝ) (v : ℂ), (Real.exp (f x).1 : ℂ) * v = Real.exp x * v ∧
        (Real.exp (g x).1 : ℂ) * v = Real.exp x * v) ∧
      Set.range f ≠ Set.range g := by sorry

end OMA.S_mo_401944
