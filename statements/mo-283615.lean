import Mathlib

/-!
# Subsequence of a sequence of digits of an algebraic irrational number

Source: https://mathoverflow.net/questions/283615
Credit: @MBMMurad

The question: "Consider an algebraic irrational number in (0,1) with binary expansion
x = ∑_{n ≥ 1} a_n / 2^n. Is it possible that the number ∑_{n ≥ 1} a_{2n} / 2^n is again algebraic
irrational?" (The asker expects not. In the comments the asker confirms that the denominator is
2^n, not 2^(2n), and a commenter writes that the answer is most likely not known; the question
has no answer.)

Formalization notes:
* `main` is the proposition asked about ("it is possible"); a proof answers yes, a disproof
  answers no.
* The `n`-th binary digit of `x ∈ (0, 1)` is `a_n = ⌊2^n x⌋ mod 2` (`n ≥ 1`). An irrational number
  has a unique binary expansion, so this is the binary expansion of the question.
* `evenDigitNumber x = ∑_{n ≥ 1} a_{2n} / 2^n`, written with `n + 1` for `n ≥ 1`.
* "Algebraic irrational" is `IsAlgebraic ℚ y ∧ Irrational y`.
-/

namespace OMA.S_mo_283615

/-- The `n`-th binary digit `a_n = ⌊2^n x⌋ mod 2` of a number `x ∈ (0, 1)`. -/
noncomputable def binDigit (x : ℝ) (n : ℕ) : ℕ :=
  ⌊(2 : ℝ) ^ n * x⌋₊ % 2

/-- `∑_{n ≥ 1} a_{2n} / 2^n`, the number whose binary digits are the even-indexed digits of `x`. -/
noncomputable def evenDigitNumber (x : ℝ) : ℝ :=
  ∑' n : ℕ, (binDigit x (2 * (n + 1)) : ℝ) / 2 ^ (n + 1)

/-- Some algebraic irrational `x ∈ (0, 1)` has `∑ a_{2n} / 2^n` algebraic irrational too. -/
theorem main :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ IsAlgebraic ℚ x ∧ Irrational x ∧
      IsAlgebraic ℚ (evenDigitNumber x) ∧ Irrational (evenDigitNumber x) := by
  sorry

end OMA.S_mo_283615
