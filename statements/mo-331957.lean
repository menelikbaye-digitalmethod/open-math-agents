import Mathlib

/-!
# Hyperbolic intercept theorem

Source: https://mathoverflow.net/questions/331957 (tisydi, 19 May 2019).
Credit: @MattGaiser

We state the requested angle inequality for every nondegenerate triangle in the Klein
unit disk and every pair of positive weights. Points are pairs of real coordinates;
nonzero cross product expresses that the three vertices form a triangle. The map
`midpoint x p q` is exactly the Einstein weighted midpoint of x and the origin.

In the Klein model, the metric at x is a positive scalar multiple of the bilinear
form `(1 - dot x x) * dot v w + dot x v * dot x w`. Its determinant is
`1 - dot x x`. Consequently `sinSq x y` is the squared sine of the intrinsic
angle at x between the segments to the origin and to y. For a nondegenerate
triangle these sines, including the corresponding ones after applying `midpoint`,
are strictly positive. Thus each inequality between the source ratios of sines
and 1 is equivalent to the displayed inequality between squared sines. This
states precisely the disjunction the question asks to prove; it does not claim
the separate alternative contraction property mentioned in the question.
-/

noncomputable section

namespace OMA.S_mo_331957

def dot (x y : ℝ × ℝ) : ℝ := x.1 * y.1 + x.2 * y.2

def sub (x y : ℝ × ℝ) : ℝ × ℝ := (x.1 - y.1, x.2 - y.2)

def cross (x y : ℝ × ℝ) : ℝ := x.1 * y.2 - x.2 * y.1

def sinSq (x y : ℝ × ℝ) : ℝ :=
  (1 - dot x x) * (cross x y)^2 /
    (dot x x * ((1 - dot x x) * dot (sub y x) (sub y x) + (dot x (sub y x))^2))

def midpoint (x : ℝ × ℝ) (p q : ℝ) : ℝ × ℝ :=
  let g := 1 / Real.sqrt (1 - dot x x)
  (p * g * x.1 / (p * g + q), p * g * x.2 / (p * g + q))

theorem main : ∀ (x y : ℝ × ℝ) (p q : ℝ),
    dot x x < 1 → dot y y < 1 → cross x y ≠ 0 → 0 < p → 0 < q →
    sinSq x y ≤ sinSq (midpoint x p q) (midpoint y p q) ∨
    sinSq y x ≤ sinSq (midpoint y p q) (midpoint x p q) := by
  sorry


end OMA.S_mo_331957
