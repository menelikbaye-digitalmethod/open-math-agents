import Mathlib

/-!
# OEIS A394263: record closeness of Pi's digit proportions to uniform

Source: https://oeis.org/A394263
Credit: Sudharsan Rajendiran

A394263 lists the `k` for which the Euclidean distance between the vector of proportions of the
digits `0, ..., 9` among the first `k` decimal digits of Pi (starting with the leading 3) and the
uniform vector `(1/10, ..., 1/10)` sets a new minimum. The entry conjectures that the digit
proportions of an initial segment of the decimal expansion of Pi can get arbitrarily close to, but
not equal to, the uniform distribution. We state both parts: for every `ε > 0` some `k ≥ 1` has
distance below `ε`, and no `k ≥ 1` has distance `0`.

Conventions: the `j`-th digit (`j = 0, 1, ...`) is `⌊π 10^j⌋ mod 10`, so the digits are
`3, 1, 4, 1, 5, ...`. We use the squared distance `Σ_i (f_i/k - 1/10)^2`, which is below `ε^2`
exactly when the distance is below `ε`, and is zero exactly when the distance is zero.
-/

namespace OMA.S_oeis_a394263

/-- The `j`-th decimal digit of Pi, counting the leading 3 as digit 0. -/
noncomputable def piDigit (j : ℕ) : ℕ := (⌊Real.pi * 10 ^ j⌋).toNat % 10

/-- The number of occurrences of the digit `i` among the first `k` digits of Pi. -/
noncomputable def freq (k i : ℕ) : ℕ :=
  ((Finset.range k).filter fun j => piDigit j = i).card

/-- The squared Euclidean distance between the digit proportions of the first `k` digits and the
uniform distribution. -/
noncomputable def dist2 (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range 10, ((freq k i : ℝ) / k - 1 / 10) ^ 2

theorem main :
    (∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 1 ≤ k ∧ dist2 k < ε) ∧ (∀ k : ℕ, 1 ≤ k → dist2 k ≠ 0) := by
  sorry

end OMA.S_oeis_a394263
