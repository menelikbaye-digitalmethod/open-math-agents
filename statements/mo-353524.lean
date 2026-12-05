import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# The irrational numbers α such that n odd and m=⌊nα⌋ odd implies ⌊mα⌋ odd

Source: https://mathoverflow.net/questions/353524 (Sebastien Palcoux, 25 February 2020).
Credit: @yhay81

The question defines `L` as the set of irrational positive numbers `α` such that whenever `n` and
`m = ⌊n α⌋` are odd, so is `⌊m α⌋`, and asks for an explicit description of `L`. That request has
no single precise answer and is not stated here. The one precise claim the question makes is its
starting observation: the golden ratio `φ = (1 + √5) / 2` belongs to `L`. That claim is stated
here, with `n` ranging over the natural numbers (an odd `n` is positive).
-/

namespace OMA.S_mo_353524

/-- If `n` and `m = ⌊n φ⌋` are odd, then `⌊m φ⌋` is odd. -/
theorem main :
    ∀ n : ℕ, Odd n → Odd ⌊(n : ℝ) * Real.goldenRatio⌋₊ →
      Odd ⌊(⌊(n : ℝ) * Real.goldenRatio⌋₊ : ℝ) * Real.goldenRatio⌋₊ := by
  sorry

end OMA.S_mo_353524
