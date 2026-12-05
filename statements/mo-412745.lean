import Mathlib

/-!
# Question about Gidas-Ni-Nirenberg result

Source: https://mathoverflow.net/questions/412745
Credit: @marcusbuffett

A counterexample in dimension four, where the critical exponent is three.
For a twice continuously differentiable even radial profile, the
four-dimensional Laplacian is $u''(r)+3u'(r)/r$ for $r>0$ and $4u''(0)$
at the origin. Restricting to a line through the centers of two spatially
translated radial functions expresses a spatial translation and dilation
as an affine change of the signed radial coordinate.
-/

namespace OMA.S_mo_412745

/-- The positive classical radial solutions in dimension four. -/
def RadialSolution (f u : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 u ∧ Function.Even u ∧ (∀ r, 0 < u r) ∧
    (∀ r > 0, -deriv (deriv u) r - 3 / r * deriv u r + f r * u r = u r ^ 3) ∧
    -4 * deriv (deriv u) 0 + f 0 * u 0 = u 0 ^ 3

theorem main :
    ∃ f u g : ℝ → ℝ,
      ContDiff ℝ 2 f ∧ Function.Even f ∧ RadialSolution f u ∧ RadialSolution f g ∧
        ¬ ∃ a b t : ℝ, ∀ r : ℝ, u r = a * g (b * r + t) := by
  sorry

end OMA.S_mo_412745
