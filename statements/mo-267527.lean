import Mathlib
/-! # Fractional Sobolev spaces
https://mathoverflow.net/questions/267527

We test the proposed restriction inclusion at order one on the smooth interval
(0,π), in its explicit normalized Dirichlet eigenbasis. It would in particular
hold on the Schwartz subspace of the whole-space Sobolev space.
-/
namespace OMA.S_mo_267527
open Real MeasureTheory
noncomputable def term (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  (Real.sqrt (2 / π) * (∫ x in (0:ℝ)..π, f x * sin (((n:ℝ)+1)*x)))^2 * (1+((n:ℝ)+1)^2)
theorem main : ∀ f : SchwartzMap ℝ ℝ, Summable (term f) := by sorry
end OMA.S_mo_267527
