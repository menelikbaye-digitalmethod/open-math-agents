import Mathlib

/-! # Mohr circle curvatures in constant negative Gauss curvature K Chebyshev net
https://mathoverflow.net/questions/441498

Pointwise in a principal orthonormal frame, `c,s` are the components of the unit tangent. The other datum is obtained by rotating the tangent by a right angle, not by changing the definition of zero normal curvature. -/
namespace OMA.S_mo_441498

theorem main : ∀ (a b c s : ℝ), a*b < 0 → c^2+s^2=1 →
    let K := a*b
    let H := (a+b)/2
    let n := a*c^2+b*s^2
    let t := (b-a)*c*s
    let m := a*s^2+b*c^2
    (n-H)^2+t^2=((a-b)/2)^2 ∧
    (n-H)^2+t^2 ≠ H^2 ∧
    n^2-n*(a+b)+t^2+K=0 ∧
    (t^2+K=0 ↔ n=0 ∨ n=2*H) ∧
    (n=0 ↔ m=2*H) ∧ (n=2*H ↔ m=0) := by sorry

end OMA.S_mo_441498
