import Mathlib

/-! # Properties of shapes defined by locus of points with a function of distances
https://mathoverflow.net/questions/360815

With no regularity condition on the function, every planar subset is a locus,
using the three fixed foci (0,0), (1,0), and (0,1).
-/
namespace OMA.S_mo_360815

noncomputable def distance (p q : ℝ × ℝ) : ℝ := Real.sqrt ((p.1-q.1)^2 + (p.2-q.2)^2)

theorem main : ∀ S : Set (ℝ × ℝ), ∃ f : ℝ → ℝ → ℝ → ℝ,
    S = {p | f (distance p (0,0)) (distance p (1,0)) (distance p (0,1)) = 0} := by sorry
end OMA.S_mo_360815
