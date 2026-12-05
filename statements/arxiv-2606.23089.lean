import Mathlib

/-!
# Table Problem Revisited

Conjecture 4.6 of Xiao-Song Yang, on square tables on saddle surfaces.
Source: https://arxiv.org/abs/2606.23089
-/

namespace OMA.S_arxiv_2606_23089

abbrev Point := ℝ × ℝ

/-- The monotonicity requirements of Definition 4.2 for a saddle centered at zero. -/
def Saddle (f : Point → ℝ) : Prop :=
  (∀ x x' y : ℝ, |x'| < |x| → f (x', y) < f (x, y)) ∧
  (∀ x y y' : ℝ, |y'| < |y| → f (x, y) < f (x, y'))

def dot (u v : Point) : ℝ := u.1 * v.1 + u.2 * v.2

/-- A horizontal square of side length `a`, given by orthogonal half-side vectors
`u` and `v` and centered at `c`. -/
def HorizontalSquare (f : Point → ℝ) (a : ℝ) (c : Point) : Prop :=
  ∃ u v : Point,
    dot u u = (a / 2) ^ 2 ∧ dot v v = (a / 2) ^ 2 ∧ dot u v = 0 ∧
      f (c + u + v) = f (c + u - v) ∧
      f (c + u + v) = f (c - u + v) ∧
      f (c + u + v) = f (c - u - v)

theorem main :
    ∀ (f : Point → ℝ), Continuous f → Saddle f →
      ∀ (L a : ℝ), 0 < L → 0 < a → a < L / 2 →
        ∃ c : Point, |c.1| ≤ L / 2 ∧ |c.2| ≤ L / 2 ∧ HorizontalSquare f a c := by
  sorry

end OMA.S_arxiv_2606_23089
