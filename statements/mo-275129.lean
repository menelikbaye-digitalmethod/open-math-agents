import Mathlib

/-! # Tiling of polygons in ℝ² by squares
Source: https://mathoverflow.net/questions/275129
-/
namespace OMA.S_mo_275129

structure Rect where
  l : ℝ
  r : ℝ
  b : ℝ
  t : ℝ
  lr : l < r
  bt : b < t

/-- Half-open cells assign shared edges unambiguously. -/
def Rect.contains (c : Rect) (x y : ℝ) : Prop := c.l < x ∧ x ≤ c.r ∧ c.b < y ∧ y ≤ c.t

noncomputable def cover (s : Finset Rect) (x y : ℝ) : ℕ := by
  classical
  exact (s.filter (fun c => c.contains x y)).card

/-- For any rectangular decomposition of an orthogonal region, a square tiling
of the same region forces every alternating rational-bilinear area test to vanish.
Equal coverage multiplicities also allow the statement to apply to multicovers. -/
theorem main : ∀ (R S : Finset Rect), (∀ x y, cover R x y = cover S x y) →
    (∀ c ∈ S, c.r - c.l = c.t - c.b) → ∀ a b : ℝ →ₗ[ℚ] ℝ,
    ∑ c ∈ R, (a (c.r - c.l) * b (c.t - c.b) - b (c.r - c.l) * a (c.t - c.b)) = 0 := by sorry

end OMA.S_mo_275129
