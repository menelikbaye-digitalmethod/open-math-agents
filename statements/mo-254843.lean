import Mathlib

/-!
# A question on the smallest singular value

Source: https://mathoverflow.net/questions/254843
Credit: @Aryan-Poonacha

What is the largest exponent d for which the volume divided by r^d
stays bounded as r tends to zero from above? I take real matrices with
positive dimensions and use Lebesgue measure on their rows. Acting on row
coefficients gives the transpose map. The two norm inequalities express
the conditions on the largest and smallest singular values by their
variational definitions. There are no other asks. The source had no
accepted answer on 2026-11-29. Anthony Quas gave the row-distance argument
on 2016-11-16 and discussed the dimension-dependent factor with Terry Tao
on 2016-11-17. Only the Lean formalization is this submission's own.
-/

namespace OMA.S_mo_254843
open MeasureTheory

abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)
abbrev Rows (n m : ℕ) := Fin n → E m

noncomputable def combine {n m} (A : Rows n m) (u : E n) : E m :=
  ∑ i, u i • A i

def region (n m : ℕ) (r : ℝ) : Set (Rows n m) :=
  {A | (∀ u, ‖combine A u‖ ≤ ‖u‖) ∧ ∃ u, ‖combine A u‖ < r * ‖u‖}

theorem main : ∀ (n m : ℕ), 0 < n → n ≤ m →
    IsGreatest {d : ℝ | ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
      ∀ r : ℝ, 0 < r → r < ε →
        volume (region n m r) ≤ ENNReal.ofReal (C * r ^ d)}
      ((m : ℝ) - (n : ℝ) + 1) := by
  sorry

end OMA.S_mo_254843
