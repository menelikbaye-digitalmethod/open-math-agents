import Mathlib

/-! # The relation between the constant and the domain in the Lᵖ theory of second order elliptic equation
https://mathoverflow.net/questions/496987

Counterexample formulation: for every proposed diameter prefactor and every
upper cutoff for the diameter, there is a smaller smooth bounded domain and
a smooth zero-trace function violating the estimate. We take n=1, p=2:
on (0,r) the Hessian and the Laplacian are both the second derivative and
the diameter is r. Restrictions of globally smooth functions vanishing at
both endpoints belong to W²,² ∩ H¹₀ on this bounded interval.
-/
namespace OMA.S_mo_496987

open MeasureTheory

noncomputable def secondNorm (r : ℝ) (u : ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ x in Set.Ioo 0 r, (deriv (deriv u) x)^2)

theorem main : ∀ K δ : ℝ, 0 < K → 0 < δ → ∃ r : ℝ, 0 < r ∧ r < δ ∧
    ∃ u : ℝ → ℝ, ContDiff ℝ ⊤ u ∧ u 0 = 0 ∧ u r = 0 ∧
      K * r * secondNorm r u < secondNorm r u := by sorry

end OMA.S_mo_496987
