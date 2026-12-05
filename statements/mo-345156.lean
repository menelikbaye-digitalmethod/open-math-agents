import Mathlib
/-!
# A smooth degenerate navigation function on the disk
For the question about relaxing the Morse condition, the polynomial
f(x,y)=(x²+y²)² is smooth, has a unique critical point and minimum at
the origin, and is maximal on the unit-circle boundary of the disk.
Both coordinate second derivatives at the minimum vanish, so it is
not Morse there.
Source: https://mathoverflow.net/questions/345156
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_345156

def f (p : ℝ × ℝ) : ℝ := (p.1^2 + p.2^2)^2

theorem main : ContDiff ℝ ⊤ f ∧
  (∀ x y : ℝ, HasDerivAt (fun t => f (t,y)) (4*x*(x^2+y^2)) x ∧
    HasDerivAt (fun t => f (x,t)) (4*y*(x^2+y^2)) y) ∧
  (∀ x y : ℝ, 0 ≤ f (x,y) ∧ (f (x,y)=0 ↔ x=0 ∧ y=0) ∧
    (x^2+y^2 ≤ 1 → f (x,y) ≤ 1) ∧ (x^2+y^2=1 → f (x,y)=1)) ∧
  (∀ x y : ℝ, (4*x*(x^2+y^2)=0 ∧ 4*y*(x^2+y^2)=0) ↔ x=0 ∧ y=0) ∧
  (deriv (fun x => deriv (fun t => f (t,0)) x) 0 = 0) ∧
  (deriv (fun y => deriv (fun t => f (0,t)) y) 0 = 0) := by sorry
end OMA.S_mo_345156