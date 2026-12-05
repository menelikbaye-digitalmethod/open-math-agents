import Mathlib

/-!
# Are 0-additive sequences always regular?

Source: https://mathoverflow.net/questions/470827
Credit: @journeyseeker29-dotcom

A strictly increasing sequence of positive integers is `0`-additive with base `{a, b}` (`0 < a < b`)
when `a₁ = a`, `a₂ = b`, and for `n > 2`, `aₙ` is the least integer exceeding `aₙ₋₁` that has no
representation `aᵢ + aⱼ = aₙ` with `1 ≤ i < j < n`. It is regular when its successive differences are
eventually periodic. Queneau (Sur les suites s-additives, J. Combin. Theory A 12 (1972)) computed the
periods for the bases `{1, k}` and `{2, k}`; the question quotes Finch (Are 0-additive sequences always
regular?, Amer. Math. Monthly 99 (1992)): from the sheer magnitude of Queneau's computations it can be
conjectured that all `0`-additive sequences are regular. We state this conjecture.

Reading choices:
* Bases are two-element sets `{a, b}` with `0 < a < b`, as in Queneau's `P₀(a, b)` quoted in the question.
* Indices start at `0` (`u 0 = a`, `u 1 = b`).
* Regular: there are `N` and a period `p > 0` with `u (n + p + 1) - u (n + p) = u (n + 1) - u n` for
  all `n ≥ N` (eventually periodic differences; the sequence is increasing, so these are `ℕ` differences).
-/

namespace OMA.S_mo_470827

/-- `u` is the `0`-additive sequence with base `{a, b}`. -/
def IsZeroAdditive (a b : ℕ) (u : ℕ → ℕ) : Prop :=
  u 0 = a ∧ u 1 = b ∧ ∀ n, 2 ≤ n →
    u n = sInf {m : ℕ | u (n - 1) < m ∧ ¬ ∃ i j : ℕ, i < j ∧ j < n ∧ u i + u j = m}

/-- The successive differences of `u` are eventually periodic. -/
def IsRegular (u : ℕ → ℕ) : Prop :=
  ∃ N p : ℕ, 0 < p ∧ ∀ n, N ≤ n → u (n + p + 1) - u (n + p) = u (n + 1) - u n

/-- Finch's conjecture: every `0`-additive sequence (with a two-element base) is regular. -/
theorem main : ∀ a b : ℕ, 0 < a → a < b → ∀ u : ℕ → ℕ, IsZeroAdditive a b u → IsRegular u := by
  sorry

end OMA.S_mo_470827
