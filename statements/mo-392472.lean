import Mathlib

/-!
# MO 392472: a small quadratic residue of the form x⁴ + y⁴

Source: https://mathoverflow.net/questions/392472
Credit: @antonumias24-tech

Question 1 of the source (Zhi-Wei Sun): for each prime `p > 541`, is there a number of the form
`x⁴ + y⁴` which is smaller than `p` and a quadratic residue modulo `p`?

Translation choices.
* The source writes `x, y ∈ ℤ`, but with `y = 0` the number `1 = 1⁴ + 0⁴` would be a quadratic residue for
  every prime and the question, with its threshold `541`, would be empty. The threshold is exactly right
  when `x` and `y` are nonzero: `541` is the largest prime with no quadratic residue `x⁴ + y⁴ < p`, `x, y ≠ 0`.
  We therefore take `x` and `y` nonzero; since only `x⁴` and `y⁴` matter, we take them positive natural numbers.
* Being a quadratic residue modulo `p` is `IsSquare` in `ZMod p`; here `0 < x⁴ + y⁴ < p`, so the residue is
  nonzero.
* Questions 2 and 3 of the source are separate questions and are not formalized here.
-/

namespace OMA.S_mo_392472

/-- For every prime `p > 541` there are positive integers `x, y` with `x⁴ + y⁴ < p` and `x⁴ + y⁴`
a quadratic residue modulo `p`. -/
theorem main : ∀ p : ℕ, p.Prime → 541 < p →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ^ 4 + y ^ 4 < p ∧ IsSquare ((x ^ 4 + y ^ 4 : ℕ) : ZMod p) := by
  sorry

end OMA.S_mo_392472
