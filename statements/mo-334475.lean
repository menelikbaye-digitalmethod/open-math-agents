import Mathlib.Data.Nat.GCD.Basic

/-!
# Heuristic for lower bounding the time for integer factorization?

Source: https://mathoverflow.net/questions/334475 (asked in June 2019).
Credit: @yhay81

The question wants to show that a class of "simplified" factorization algorithms, which draw
candidates `a` and test `1 < gcd(a, n) < n`, cannot factor in polynomial time. It starts:
"First notice that `∃ d : 1 < d < n, d ∣ n` is equivalent to `∃ x : 1 < gcd(x, n) < n`."

Stated here: that equivalence, for every natural number `n`.

Not stated here: the heuristic lower bound for simplified factorization algorithms.
-/

namespace OMA.S_mo_334475

/-- `n` has a nontrivial divisor iff some `x` has `1 < gcd(x, n) < n`. -/
theorem main :
    ∀ n : ℕ, (∃ d, 1 < d ∧ d < n ∧ d ∣ n) ↔ ∃ x : ℕ, 1 < Nat.gcd x n ∧ Nat.gcd x n < n := by
  sorry

end OMA.S_mo_334475
