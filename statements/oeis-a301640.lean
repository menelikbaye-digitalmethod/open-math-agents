import Mathlib

/-!
# A301640: largest `k` such that `n^2 - 3*2^k` can be written as `x^2 + 2*y^2`

Source: https://oeis.org/A301640
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A301640(n) (offset 1) is the largest integer `k` such that `n^2 - 3*2^k` can be written as
`x^2 + 2*y^2` with `x` and `y` integers, or -1 if no such `k` exists:
-1, 0, 1, 2, 3, 3, 4, 4, 4, 5, 5, 5, 5, 6, ... For instance `a(3) = 1` since
`3^2 - 3*2^1 = 2^2 + 2*1^2`.

Conjecture (Zhi-Wei Sun): `a(n) > 0.6*log_2(log_2 n)` for all `n > 2`, and also
`lim inf_{n->infinity} a(n)/(log n) = 0`.

Formalization notes:
* `Rep n k` says that `n^2 - 3*2^k` is of the form `x^2 + 2y^2` (so `3*2^k <= n^2`, and the
  admissible `k` are bounded). `a(n)` is the largest such `k`.
* First part: `a(n) > 0.6*log_2(log_2 n)` holds exactly when some admissible `k` exceeds the
  bound; 0.6 is written `3/5`.
* Second part: since `a(n) >= 0` under the first part, the lower limit of `a(n)/log n` is 0
  exactly when, for every `eps > 0`, infinitely many `n` have all their admissible `k` below
  `eps * log n`.
-/

namespace OMA.S_oeis_a301640

/-- `n^2 - 3 * 2^k = x^2 + 2 y^2` for some integers `x`, `y`. -/
def Rep (n k : ℕ) : Prop :=
  ∃ x y : ℤ, (n : ℤ) ^ 2 - 3 * 2 ^ k = x ^ 2 + 2 * y ^ 2

/-- `a(n) > 0.6 log₂ log₂ n` for all `n > 2`, and `lim inf a(n)/log n = 0`. -/
theorem main :
    (∀ n : ℕ, 2 < n → ∃ k : ℕ, Rep n k ∧
        (3 / 5 : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) < (k : ℝ)) ∧
      ∀ ε : ℝ, 0 < ε →
        {n : ℕ | ∀ k : ℕ, Rep n k → (k : ℝ) < ε * Real.log (n : ℝ)}.Infinite := by
  sorry

end OMA.S_oeis_a301640
