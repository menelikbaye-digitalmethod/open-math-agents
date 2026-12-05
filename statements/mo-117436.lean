import Mathlib

namespace OMA.S_mo_117436

/-- The standard unit sphere in real Euclidean space of dimension `n + 1`. -/
abbrev UnitSphere (n : ℕ) :=
  ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

/-- A round `k`-sphere is a nondegenerate section of the unit sphere by an
affine subspace of dimension `k + 1`. Two distinct points in the section
exclude empty and tangent sections. -/
def IsRoundSphere {n : ℕ} (k : ℕ) (s : Set (UnitSphere n)) : Prop :=
  s.Nontrivial ∧
    ∃ A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1))),
      Module.finrank ℝ A.direction = k + 1 ∧ s = {x | x.val ∈ A}

/--
# A Problem about spherical transformation (circle mapping)

Asked by woodbass on MathOverflow. https://mathoverflow.net/questions/117436

For every `n ≥ 3`, if a function from the n-sphere to itself sends each round
circle into some round circle, does it send each round (n−1)-sphere into some
round (n−1)-sphere?

The opening sentence uses the standard sphere, modeled here as the unit
sphere in real Euclidean (n+1)-space. The sentence specifying ordinary round
circles gives the affine-section convention. The question about (n−1)-spheres
uses the same round convention in dimension n−1. Affine sections allow great
and small spheres, and nondegeneracy ensures the stated sphere dimension.
The sentence ruling out additional assumptions is represented by an arbitrary
function. The opening and closing sentences use containment, expressed by
image inclusion with a target sphere chosen for each source sphere.

For n = 3, exact rational arithmetic compared the sections x₃ = 0, x₄ = h
and x₄ = h (coordinates numbered from one) with circles and 2-spheres of
squared radius 1 − h². The checks used h = 0 and 3/5 for great and small
sections, h = 1 for a singleton, and h = 6/5 for an empty section. A singleton
constant image inside the nondegenerate sections gives strict inclusion.
-/
theorem main :
    ∀ (n : ℕ), 3 ≤ n → ∀ f : UnitSphere n → UnitSphere n,
    (∀ C : Set (UnitSphere n), IsRoundSphere 1 C →
      ∃ D : Set (UnitSphere n), IsRoundSphere 1 D ∧ f '' C ⊆ D) →
    ∀ S : Set (UnitSphere n), IsRoundSphere (n - 1) S →
      ∃ T : Set (UnitSphere n), IsRoundSphere (n - 1) T ∧ f '' S ⊆ T := by
  sorry

end OMA.S_mo_117436
