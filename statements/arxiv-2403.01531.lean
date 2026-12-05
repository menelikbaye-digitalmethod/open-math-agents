import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace OMA.S_arxiv_2403_01531

/-- The radius-one Cygan sphere with center `(-2k,0)`, in horospherical
coordinates. The last coordinate is the nonnegative height. -/
def starSphere (k : ℤ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | 0 ≤ p.2.2.2 ∧
    ((p.1 + 2 * (k : ℝ)) ^ 2 + p.2.1 ^ 2 + p.2.2.2) ^ 2 +
      (p.2.2.1 - 4 * (k : ℝ) * p.2.1) ^ 2 = 1}

/-- Ma, Xie and Xu, Proposition 3.4 (4) and (8). The two adjacent star
spheres meet at the single ideal point at horizontal coordinate `-1`. -/
theorem main :
    (∀ k : ℤ, 2 ≤ |k| → Disjoint (starSphere 0) (starSphere k)) ∧
    starSphere 0 ∩ starSphere 1 = {(-1, 0, 0, 0)} := by sorry

end OMA.S_arxiv_2403_01531
