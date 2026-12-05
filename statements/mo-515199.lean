import Mathlib

/-!
# Irrationally bounded sums

Source: https://mathoverflow.net/questions/515199
Credit: @artnoage

The natural floor agrees with the usual floor for the nonnegative arguments in
the statement. The sum over `range (10 ^ n)` is reindexed to start at one.
-/

namespace OMA.S_mo_515199

theorem main :
    ∀ u : ℕ → ℝ, (∀ n : ℕ, |u n| ≤ 1) →
      ∃ x : ℝ, Irrational x ∧ x ∈ Set.Icc (1 : ℝ) 2 ∧
        ∀ n : ℕ,
          |(∑ k ∈ Finset.range (10 ^ n), u (k + 1)) - u ⌊x * (10 : ℝ) ^ n⌋₊| ≤
            (10 : ℝ) ^ n - 1 := by
  sorry

end OMA.S_mo_515199
