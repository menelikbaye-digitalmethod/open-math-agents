import Mathlib

/-!
# OEIS A348348: smallest k such that j*k - 1 and j*k + 1 are prime for 1 <= j <= n

Source: https://oeis.org/A348348
Credit: Sudharsan Rajendiran

A348348(n), for `n ≥ 1`, is the smallest `k` such that `j*k - 1` and `j*k + 1` are both prime for
every `1 ≤ j ≤ n` (data `4, 6, 6, 21968100, ...`). The entry gives a heuristic argument (via the
Hardy-Littlewood conjecture and Borel-Cantelli) suggesting that `a(n)` exists for all `n`. We state
this existence claim: for every `n ≥ 1` there is such a `k`.

Conventions: `k` ranges over `ℕ`; truncated subtraction is harmless since `k = 0` never qualifies
(`0` is not prime). `a n` is the least such `k`, defined via `sInf`; the theorem asserts that the
defining set is nonempty, i.e. that `a n` is a genuine value.
-/

namespace OMA.S_oeis_a348348

/-- `k` qualifies for `n`: `j*k - 1` and `j*k + 1` are prime for all `1 ≤ j ≤ n`. -/
def Qualifies (n k : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ n → (j * k - 1).Prime ∧ (j * k + 1).Prime

/-- A348348(n): the smallest qualifying `k`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k | Qualifies n k}

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k, Qualifies n k := by
  sorry

end OMA.S_oeis_a348348
