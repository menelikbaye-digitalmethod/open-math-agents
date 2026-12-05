import Mathlib

/-!
# MathOverflow 301487: Integral element over p-adic power series

Source: https://mathoverflow.net/questions/301487
Credit: @YevhenDiachenko0

Let Λ = ℤ_p[[X]], viewed inside ℚ_p[[X]] through the coefficientwise inclusion ℤ_p → ℚ_p, and
let B be the integral closure of Λ in ℚ_p[[X]]. Question 2 of the post (the one precise yes/no
question; Questions 1 and 1' ask for an explicit description of B) asks: does every element
F = ∑ c_n X^n of B have a positive radius of convergence, i.e. is there an integer r ≥ 0 such
that the sequence (p^(-rn) |c_n|_p)_n is bounded? Here p is any prime and ‖·‖ on ℚ_[p] is the
p-adic absolute value; membership in B is `RingHom.IsIntegralElem` for the map Λ → ℚ_p[[X]].
-/

namespace OMA.S_mo_301487

theorem main : ∀ (p : ℕ) [Fact p.Prime] (F : PowerSeries ℚ_[p]),
    (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p])).IsIntegralElem F →
    ∃ r : ℕ, BddAbove (Set.range fun n : ℕ =>
      (p : ℝ) ^ (-((r : ℤ) * n)) * ‖PowerSeries.coeff n F‖) := by
  sorry

end OMA.S_mo_301487
