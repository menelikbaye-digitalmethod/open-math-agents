import Mathlib

/-!
# OEIS A335870: the least k > 0 with T^k(n) = T^(2k)(n) for the Collatz map T

Source: https://oeis.org/A335870

A335870: "a(n) is the least k > 0 such that T^k(n) = T^(2*k)(n) (where T^k denotes the k-th
iterate of A006370, the Collatz map); a(n) = -1 if no such k exists."

Comment in the entry: "If the Collatz conjecture is true, then a(n) > 0 for all n >= 0."

Conventions.
* `T` is A006370: `T x = x / 2` for even `x` and `3 x + 1` for odd `x`, on the natural numbers
  (so `T 0 = 0`).
* `a n` follows the NAME literally, including the value `-1` when no `k` exists; offset 0. The
  definition uses `Nat.find` and is not computable; the 28 DATA terms 1, 3, 3, 6, 3, 3, 6, 15, 3,
  18, 6, 12, 9, 9, 15, 15, 3, 12, 18, 18, 6, 6, 15, 15, 9, 21, 9, 111 were reproduced with `#eval`
  by a search over `k = 1..500` for the least `k` with `T^[k] n = T^[2 * k] n`.
* The Collatz conjecture is taken in its usual form: every positive integer reaches 1 under
  iteration of `T`. It appears only as a hypothesis; the statement does not assert it.
* The statement covers all `n ≥ 0`, as in the comment.

Credit: @kristianstoyl
-/

namespace OMA.S_oeis_a335870

/-- The Collatz map A006370. -/
def T (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else 3 * x + 1

open Classical in
/-- A335870: the least `k > 0` with `T^k(n) = T^(2k)(n)`, and `-1` if no such `k` exists. -/
noncomputable def a (n : ℕ) : ℤ :=
  if h : ∃ k : ℕ, 0 < k ∧ T^[k] n = T^[2 * k] n then (Nat.find h : ℤ) else -1

/-- The Collatz conjecture: every positive integer reaches 1 under iteration of `T`. -/
def CollatzConjecture : Prop := ∀ n : ℕ, 1 ≤ n → ∃ j : ℕ, T^[j] n = 1

/-- "If the Collatz conjecture is true, then a(n) > 0 for all n >= 0." -/
theorem main : CollatzConjecture → ∀ n : ℕ, 0 < a n := by sorry

end OMA.S_oeis_a335870
