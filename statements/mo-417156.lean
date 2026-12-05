import Mathlib
/-!
# Initial direction along a curve in the Euclidean plane
For p=0 and a differentiable curve γ(t)=(x(t),y(t)) avoiding p, the
initial velocity of the unit-speed minimizing geodesic is
(x/r,y/r), r=√(x²+y²). This theorem gives its coordinate derivatives
and verifies unit length, an explicit Euclidean case of the question.
Source: https://mathoverflow.net/questions/417156
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_417156

theorem main : ∀ (x y : ℝ → ℝ) (t dx dy : ℝ),
  HasDerivAt x dx t → HasDerivAt y dy t → 0 < (x t)^2+(y t)^2 →
  let r := Real.sqrt ((x t)^2+(y t)^2)
  let dr := (2*x t*dx+2*y t*dy)/(2*r)
  HasDerivAt (fun s => x s / Real.sqrt ((x s)^2+(y s)^2)) ((dx*r-x t*dr)/r^2) t ∧
  HasDerivAt (fun s => y s / Real.sqrt ((x s)^2+(y s)^2)) ((dy*r-y t*dr)/r^2) t ∧
  (x t/r)^2+(y t/r)^2=1 := by sorry
end OMA.S_mo_417156