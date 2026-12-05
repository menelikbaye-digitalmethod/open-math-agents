import Mathlib

/-!
# A density obstruction for short intervals around smooth numbers

Source: https://mathoverflow.net/questions/480288
Credit: @romechenko

When y is a sufficiently small power of log x, the number of y-smooth
integers is too small for their x^0.99-neighborhoods to cover a positive
proportion of the integers between x and 2x. The second assertion
places such a choice of y strictly inside the source's proposed range.
-/

namespace OMA.S_mo_480288

open Filter

def IsSmooth (y : ℝ) (m : ℕ) : Prop :=
  0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → (p : ℝ) ≤ y

noncomputable def coveredProportion (x : ℕ) (y : ℝ) : ℝ := by
  classical
  exact (((Finset.Ioc x (2 * x)).filter fun n =>
    ∃ m : ℕ, IsSmooth y m ∧ |(m : ℝ) - n| ≤ (x : ℝ) ^ (99 / 100 : ℝ)).card : ℝ) / x

theorem main :
    (∀ a : ℝ, 1 < a → a < 100 / 99 →
      Tendsto (fun x : ℕ => coveredProportion x (Real.log x ^ a))
        atTop (nhds 0)) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 / 99 →
      ∃ y : ℕ → ℝ,
        (∀ᶠ x : ℕ in atTop,
          Real.log x ^ (1 + ε) < y x ∧
          y x < Real.exp (Real.log x ^ (2 / 3 : ℝ))) ∧
        Tendsto (fun x => coveredProportion x (y x)) atTop (nhds 0)) := by
  sorry

end OMA.S_mo_480288
