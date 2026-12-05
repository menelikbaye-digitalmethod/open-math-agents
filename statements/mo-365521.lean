import Mathlib

/-!
# Moving on Riemannian manifolds

Source: https://mathoverflow.net/questions/365521
Credit: @bry789123-star

The post starts from the Euclidean fact: if `a, b, c ∈ ℝⁿ` and `c` lies inside the
`n`-disk having `a` and `b` as south and north poles (the open ball with diameter `ab`),
then as `c` moves toward `a` along the segment from `c` to `a`, its distance to `b`
increases. This is stated here (class B); the post's actual question, an analogue on
Riemannian manifolds, is not what is stated.
-/

namespace OMA.S_mo_365521

theorem main : ∀ (n : ℕ) (a b c : EuclideanSpace ℝ (Fin n)),
    dist c (midpoint ℝ a b) < dist a b / 2 →
    StrictMonoOn (fun t : ℝ => dist b (AffineMap.lineMap c a t)) (Set.Icc 0 1) := by
  sorry

end OMA.S_mo_365521
