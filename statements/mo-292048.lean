import Mathlib

/-!
# No closed orbit for x' = y - x², y' = ε(a - x) when a ≠ 0

Source: https://mathoverflow.net/questions/292048
Credit: @anthoctz

The question concerns the planar system x' = y - x², y' = ε(a - x). The asker argues that it
has no closed orbit (in particular no limit cycle) when a ≠ 0, and asks whether a paper that
seems to show a canard limit cycle for this system contradicts this.

Answer: there is no contradiction with the asker's claim, which is correct: for every
ε ≠ 0 and a ≠ 0, every periodic solution (with any period T > 0) is the equilibrium
(x, y) = (a, a²), so the system has no closed orbit.
-/

namespace OMA.S_mo_292048

theorem main : ∀ a ε : ℝ, a ≠ 0 → ε ≠ 0 →
    ∀ (x y : ℝ → ℝ) (T : ℝ), 0 < T →
      (∀ t, HasDerivAt x (y t - x t ^ 2) t) →
      (∀ t, HasDerivAt y (ε * (a - x t)) t) →
      (∀ t, x (t + T) = x t ∧ y (t + T) = y t) →
      ∀ t, x t = a ∧ y t = a ^ 2 := by
  sorry

end OMA.S_mo_292048
