import Mathlib

/-!
# A342171: for k < sec(k)*csc(k), 2k/Pi is just above an even or just below an odd integer

Source: https://oeis.org/A342171
Credit: @ivillar

Status: known result (Jon E. Schoenfield, Mar 06 2021)

A342171 (José Mauricio de Oliveira Neto, Mar 04 2021), offset 1: nonnegative integers k such that
k < sec(k)*csc(k); data 1, 22, 44, 355, 710, 1065, 1420, 1775, 2130, 2485, 2840, 3195, 260515, ...

Conjecture (in the entry): 2*k/Pi is either a little more than an even integer or a little less
than an odd integer. Jon E. Schoenfield (Mar 06 2021) notes that the conjecture is true: since
sec(k)*csc(k) = 2/sin(2*k), the inequality requires sin(2*k) to be a small positive number, which
occurs only when 2*k/Pi is a little more than an even integer or a little less than an odd one.

Formalization: sec x = 1/cos x and csc x = 1/sin x as real functions (at k = 0 the product is
undefined, and in Lean it is 0, so k = 0 is not a term). The vague a little is made precise as by
less than 1/k, which tends to 0: `main` states that for every term k there is an integer m with
2m < 2k/Pi < 2m + 1/k, or 2m + 1 - 1/k < 2k/Pi < 2m + 1.
-/

namespace OMA.S_oeis_a342171

/-- sec x = 1/cos x. -/
noncomputable def sec (x : ℝ) : ℝ := 1 / Real.cos x

/-- csc x = 1/sin x. -/
noncomputable def csc (x : ℝ) : ℝ := 1 / Real.sin x

/-- For every k with k < sec(k)*csc(k), 2k/Pi exceeds an even integer by less than 1/k, or falls
short of an odd integer by less than 1/k. -/
theorem main : ∀ k : ℕ, (k : ℝ) < sec k * csc k →
    ∃ m : ℤ, (2 * (m : ℝ) < 2 * k / Real.pi ∧ 2 * k / Real.pi < 2 * m + 1 / k) ∨
      (2 * (m : ℝ) + 1 - 1 / k < 2 * k / Real.pi ∧ 2 * k / Real.pi < 2 * m + 1) := by
  sorry

end OMA.S_oeis_a342171
