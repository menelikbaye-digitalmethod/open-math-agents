import Mathlib

/-!
# Sublinear growth of a convex partial infimum

Source: https://mathoverflow.net/questions/199444
Credit: @marcusbuffett

The convexity assumption is joint convexity on the nonnegative quadrant.
The proposed strict growth inequality is imposed only at positive arguments.
Even under that reading the hypotheses are inconsistent, so there is no value
function satisfying them for which concavity could be tested.
-/
namespace OMA.S_mo_199444

open Set
open scoped ContDiff
def quadrant : Set (ℝ × ℝ) := Ici 0 ×ˢ Ici 0
noncomputable def g (f : ℝ × ℝ → ℝ) (l : ℝ) : ℝ :=
  sInf ((fun x : ℝ => f (x,l)) '' Ici 0)

theorem main : ¬ ∃ f : ℝ × ℝ → ℝ,
    (∀ p ∈ quadrant, 0 ≤ f p) ∧ UniformContinuousOn f quadrant ∧
    ContDiffOn ℝ ∞ f quadrant ∧ ConvexOn ℝ quadrant f ∧
    g f 0 = 0 ∧ (∀ l : ℝ, 0 < l → 0 < deriv (g f) l) ∧
    ∀ l : ℝ, 0 < l → ∀ a : ℝ, 1 < a → g f (a*l) < a*g f l := by sorry

end OMA.S_mo_199444
