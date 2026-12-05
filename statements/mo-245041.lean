import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Monotone.Defs

/-!
# A two-point monotonicity inequality

The complete monotonicity question from
https://mathoverflow.net/questions/245041/a-two-point-inequality
is stated for every real x,y,b, including both signs of x and all b.
Here decreasing means nonincreasing on the entire half-line t≥0.
The formula for M and the nested square root in B are the literal source
formulas. Every square root has a nonnegative argument by its elementary
sum-of-squares structure; Real.sqrt imposes no extra domain restriction.
-/

namespace OMA.S_mo_245041

noncomputable def M (p q : ℝ) : ℝ :=
  (2 * p - Real.sqrt (p ^ 2 + q ^ 2)) *
    Real.sqrt (p + Real.sqrt (p ^ 2 + q ^ 2))

noncomputable def B (x y b t : ℝ) : ℝ :=
  M (x + t) (Real.sqrt (t ^ 2 + (y + b * t) ^ 2))

theorem main : ∀ x y b : ℝ,
    AntitoneOn (fun t => B x y b t + B x y b (-t)) (Set.Ici 0) := by
  sorry

end OMA.S_mo_245041
