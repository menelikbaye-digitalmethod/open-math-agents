import Mathlib

/-!
# A335337: First occurrences in A335294

Source: https://oeis.org/A335337
-- Credit: @julianibarz

Statement:
Conjecture: a(n) > 0 for all n.

Conventions:
- A335337 has offset 0: n ranges over all natural numbers, including 0.
- A335294 has offset 1, starts with 1, and for k >= 2 is
  pi(k) - pi(sum of its terms at indices 1 through k - 1).
- partialSum k is that sequence's sum through index k; partialSum 0 = 0.
  The sequence is nonnegative, so natural subtraction gives its difference.
- a n is the least positive index k with A335294(k) = n, or the integer -1
  if there is no such index. The auxiliary value at index 0 is excluded.
-/

namespace OMA.S_oeis_a335337

def partialSum : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 =>
      let s := partialSum (k + 1)
      s + (Nat.primeCounting (k + 2) - Nat.primeCounting s)

def a335294 (k : ℕ) : ℕ :=
  if k = 1 then 1
  else Nat.primeCounting k - Nat.primeCounting (partialSum (k - 1))

noncomputable def a (n : ℕ) : ℤ := by
  classical
  exact if h : ∃ k : ℕ, 0 < k ∧ a335294 k = n then (Nat.find h : ℤ)
    else -1

theorem main : ∀ n : ℕ, a n > 0 := by
  sorry

end OMA.S_oeis_a335337
