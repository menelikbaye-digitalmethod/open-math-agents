import Mathlib

/-!
# Discrete p-Laplacian

Source: https://mathoverflow.net/questions/195887
Credit: @marcusbuffett

The discrete weighted p-Laplacian is
Delta_(p,w) u(x) = sum_y |u(y) - u(x)|^(p-2) (u(y) - u(x)) w(x,y).
In the one dimensional free case w(x,y) = 1 exactly when |y - x| = 1, so on functions
u : Z -> R the sum runs over the two neighbours y = x - 1 and y = x + 1. The asker believes
that, unlike what they expect in the continuous case, the discrete 4-Laplacian is not equal to
the discrete bi-Laplacian Delta o Delta (where Delta is the 2-Laplacian), and asks whether this
is right. We state that it is: the two operators differ.
-/

namespace OMA.S_mo_195887

/-- The free discrete `p`-Laplacian on `ℤ` (for `p ≥ 2`). -/
noncomputable def lap (p : ℕ) (u : ℤ → ℝ) (x : ℤ) : ℝ :=
  |u (x + 1) - u x| ^ (p - 2) * (u (x + 1) - u x) +
    |u (x - 1) - u x| ^ (p - 2) * (u (x - 1) - u x)

/-- The discrete 4-Laplacian is not the discrete bi-Laplacian. -/
theorem main : lap 4 ≠ fun u => lap 2 (lap 2 u) := by
  sorry

end OMA.S_mo_195887
