import Mathlib
/-!
# The figure eight knot complement in S^3
Source: https://mathoverflow.net/questions/422941
Credit: @Aryan-Poonacha
Are there two elements α and β in Γ such that α is hyperbolic (the trace squared
is real and greater than four), such that β is strictly loxodromic (the trace
squared is not in the interval [0,∞)), and such that the fixed points of α and β
are in the same line and the geodesics passing through the fixed points do not intersect?
There are no further asks. The question had no accepted answer on 2026-11-29 UTC.
The answer and proof here are this submission's own. We use determinant-one lifts. Above the boundary line p + t*d, the coordinates (t,h)
represent horizontal position p + t*d and height ‖d‖*h in the upper half-space.
-/
namespace OMA.S_mo_422941

open Matrix

abbrev SL2 := Matrix.SpecialLinearGroup (Fin 2) ℂ

noncomputable def groupLift (w : ℂ) : Subgroup SL2 :=
  Subgroup.closure {g : SL2 | g.1 = !![1, 1; 0, 1] ∨ g.1 = !![1, 0; -w, 1]}

def fixesFinite (g : SL2) (z : ℂ) : Prop :=
  g.1 0 0 * z + g.1 0 1 = z * (g.1 1 0 * z + g.1 1 1)

def axisOn (g : SL2) (p d : ℂ) (L : Set (ℝ × ℝ)) : Prop :=
  (∃ u v : ℝ, u ≠ v ∧ fixesFinite g (p + (u : ℂ) * d) ∧
    fixesFinite g (p + (v : ℂ) * d) ∧
    L = {q | 0 < q.2 ∧ (q.1 - u) * (q.1 - v) + q.2 ^ 2 = 0}) ∨
  (g.1 1 0 = 0 ∧ ∃ u : ℝ, fixesFinite g (p + (u : ℂ) * d) ∧
    L = {q | 0 < q.2 ∧ q.1 = u})

theorem main :
    ∀ w : ℂ, w ^ 3 = 1 → w ≠ 1 →
      ∃ a ∈ groupLift w, ∃ b ∈ groupLift w,
        (∃ r : ℝ, 4 < r ∧ (Matrix.trace a.1) ^ 2 = (r : ℂ)) ∧
        (¬ ∃ r : ℝ, 0 ≤ r ∧ (Matrix.trace b.1) ^ 2 = (r : ℂ)) ∧
        ∃ p d : ℂ, ∃ L K : Set (ℝ × ℝ),
          d ≠ 0 ∧ axisOn a p d L ∧ axisOn b p d K ∧ Disjoint L K := by
  sorry

end OMA.S_mo_422941