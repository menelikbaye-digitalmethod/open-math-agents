import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace OMA.S_arxiv_2205_11167

/-- Real coordinates of a Cygan sphere center, together with its radius to the fourth power. -/
structure SpinalSphere where
  realCenter : ℝ
  imagCenter : ℝ
  verticalCenter : ℝ
  radiusFourth : ℝ

def sphereB : SpinalSphere := ⟨1, 1, 0, 16⟩

def sphereBInv : SpinalSphere := ⟨1, -1, 4, 16⟩

/-- The eight spinal spheres listed in Table 1. -/
noncomputable def spinalSpheres : List SpinalSphere :=
  [sphereB, sphereBInv, ⟨7/5, 1/5, 4, 16/5⟩, ⟨3/5, 1/5, -4/5, 16/5⟩,
    ⟨0, 0, 4, 4⟩, ⟨2, 0, 0, 4⟩, ⟨3/5, -1/5, 24/5, 16/5⟩,
    ⟨7/5, -1/5, 0, 16/5⟩]

def SpinalSphere.Exterior (s : SpinalSphere) (x y t : ℝ) : Prop :=
  s.radiusFourth ≤ ((x - s.realCenter)^2 + (y - s.imagCenter)^2)^2 +
    (t - s.verticalCenter + 2 * (y * s.realCenter - x * s.imagCenter))^2

/-- The closed exteriors of the Table 1 spheres and every translate under A
from equation (2). The coordinates in the predicate are those of A to the power −k. -/
def OnIdealFordBoundary (x y t : ℝ) : Prop :=
  ∀ (k : ℤ) (s : SpinalSphere), s ∈ spinalSpheres →
    s.Exterior (x - 2 * k) y (t + 4 * k * y)

/-- Proposition 4.7. The real axis misses the ideal boundary of the Ford domain. -/
theorem main : ∀ x : ℝ, ¬ OnIdealFordBoundary x 0 0 := by sorry

end OMA.S_arxiv_2205_11167
