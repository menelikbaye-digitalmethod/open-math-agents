import Mathlib

/-!
# Monotonicity properties of Poisson distributions

Source: https://mathoverflow.net/questions/150796
Credit: @artnoage

The source asks to prove, for a Poisson distribution with rate `m` and
`p(i) = m^i / i! * exp(-m)`, and every natural number `x`, the inequality
`(∑_{i ≥ x+1} p i) * (∑_{i=0}^{x-1} p i) ≤ p x * ∑_{i ≥ 1} min(i, x) * p i`.
Modelling choices: the rate `m` is a real number with `0 < m`, `x : ℕ` is arbitrary
(including `x = 0`, where both sides are `0`). The infinite sums are `tsum`s, reindexed
to start at `0` (`i ↦ i + x + 1` for the tail, `i ↦ i + 1` for the second sum); the
finite sum over `0 ≤ i ≤ x - 1` is a sum over `Finset.range x`. Here the infinite sums
are all summable, so no junk values of `tsum` occur.
-/

namespace OMA.S_mo_150796

/-- The Poisson probability of `i` when the rate parameter is `m`. -/
noncomputable def p (m : ℝ) (i : ℕ) : ℝ := m ^ i / (i.factorial : ℝ) * Real.exp (-m)

theorem main : ∀ (m : ℝ) (x : ℕ), 0 < m →
    (∑' i : ℕ, p m (i + x + 1)) * (∑ i ∈ Finset.range x, p m i) ≤
      p m x * ∑' i : ℕ, ((min (i + 1) x : ℕ) : ℝ) * p m (i + 1) := by
  sorry

end OMA.S_mo_150796
