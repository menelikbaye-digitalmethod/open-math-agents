import Mathlib
/-! # Behaviour of geodesics on surfaces as one of the two endpoints moves slightly
https://mathoverflow.net/questions/249584

Test the asserted conclusions on a punctured flat cylinder, in covering coordinates.
The source is the origin; the puncture and all its horizontal integer translates
are deleted. Constant-speed geodesic segments lift to straight segments, indexed
by the winding integer. Deleting a discrete set does not change the infimal path
lengths (one may detour around each puncture by arbitrarily small arcs), so a
minimizer must attain the least squared displacement among all lifts.
-/
namespace OMA.S_mo_249584

def clear (a b x y : ℝ) (k : ℤ) : Prop := ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ n : ℤ,
  (t*(x+k), t*y) ≠ (a+n,b)
def shortest (a b x y : ℝ) (k : ℤ) : Prop := clear a b x y k ∧ ∀ j : ℤ,
  (x+k)^2+y^2 ≤ (x+j)^2+y^2

theorem main : ∀ a b x y d e : ℝ, (d ≠ 0 ∨ e ≠ 0) → (∃! k, shortest a b x y k) →
  ∃ h : ℝ, h ≠ 0 ∧ (h*d ∉ Set.range ((↑) : ℤ → ℝ) ∨ h*e ≠ 0) ∧
  (∃! k, shortest a b (x+h*d) (y+h*e) k) ∧
  (∀ s ∈ Set.Icc (0:ℝ) 1, ∃! k, shortest a b (x+s*h*d) (y+s*h*e) k) ∧
  ∃ w : ℝ → ℤ, ContinuousOn w (Set.Icc 0 1) ∧ ∀ s ∈ Set.Icc (0:ℝ) 1,
    shortest a b (x+s*h*d) (y+s*h*e) (w s) := by sorry
end OMA.S_mo_249584
