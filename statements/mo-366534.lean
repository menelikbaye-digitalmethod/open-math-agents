import Mathlib

/-! # Derivative of a pullback by a 2-parameter family
https://mathoverflow.net/questions/366534

Pointwise in a target chart and an interval coordinate, a one-form is a
smooth covector field `a`, and the pulled-back form is specified by its
coefficient on `∂t`. The formula holds for every smooth one-form, hence for a
primitive of an exact symplectic form. Smooth cutoffs allow the local coordinate
representatives to be taken globally without changing their germs. -/
namespace OMA.S_mo_366534
open scoped ContDiff

theorem main :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (a : E → E →L[ℝ] ℝ) (g : ℝ × ℝ × ℝ → E),
      ContDiff ℝ ∞ a → ContDiff ℝ ∞ g → ∀ t : ℝ,
      let p := g (0, 0, t)
      let X := deriv (fun s : ℝ => g (s, 0, t)) 0
      let Y := fun s : ℝ => deriv (fun r : ℝ => g (s, r, t)) 0
      let V := fun s r : ℝ => deriv (fun u : ℝ => g (s, r, u)) t
      let W := fun s : ℝ => deriv (V s) 0
      deriv (fun s : ℝ => deriv (fun r : ℝ => a (g (s, r, t)) (V s r)) 0) 0 =
        (fderiv ℝ (fderiv ℝ a) p X (Y 0)) (V 0 0) +
        (fderiv ℝ a p (deriv Y 0)) (V 0 0) +
        (fderiv ℝ a p (Y 0)) (deriv (fun s : ℝ => V s 0) 0) +
        (fderiv ℝ a p X) (W 0) + a p (deriv W 0) := by
  sorry

end OMA.S_mo_366534
