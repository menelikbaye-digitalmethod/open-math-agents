import Mathlib

namespace OMA.S_mo_259119

/-- The unnormalized double sum in the question is even and 2π-periodic
in each angular variable. This establishes symmetries any closed form
must have; it does not supply a closed form or assert convergence.

Source: https://mathoverflow.net/questions/259119
Formalization: Symmetries of the nested Lean tsums by termwise equality. -/
theorem main : ∀ z x y : ℝ,
    let S : ℝ → ℝ → ℝ := fun a b =>
      ∑' n : ℤ, ∑' m : ℤ,
        Real.exp (-z*Real.sqrt ((m:ℝ)^2+(n:ℝ)^2)) *
          Real.cos ((m:ℝ)*b) * Real.cos ((n:ℝ)*a)
    S (x+2*Real.pi) y = S x y ∧ S (-x) y = S x y ∧
      S x (y+2*Real.pi) = S x y ∧ S x (-y) = S x y := by
  sorry

end OMA.S_mo_259119