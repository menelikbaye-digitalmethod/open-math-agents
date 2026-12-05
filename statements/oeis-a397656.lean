import Mathlib

/-!
# OEIS A397656: every value is attained by A397224

Source: https://oeis.org/A397656
Credit: Sudharsan Rajendiran

A397224(k) is the number of ordered pairs (i, j) of positive integers with i*j = k and |i - j| a
perfect square (0 counts as a square). A397656(n) is the smallest k such that A397224(k) = n, or -1
if no such k exists. The author of A397656 conjectures that such k always exists, i.e. that
A397224 takes every value n >= 0 (offset 0 of A397656).

Conventions: an ordered pair (i, j) with i*j = k corresponds to a divisor i of k with j = k/i, so
A397224(k) counts divisors i of k with |i - k/i| a perfect square (`Nat.dist i (k / i)` is |i - k/i|). A397224 has
offset 1, so k ranges over positive integers.
-/

namespace OMA.S_oeis_a397656

open Classical in
/-- A397224(k): the number of ordered pairs (i, j) with i*j = k and |i - j| a perfect square. -/
noncomputable def b (k : ℕ) : ℕ :=
  (k.divisors.filter (fun i => IsSquare (Nat.dist i (k / i)))).card

theorem main : ∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧ b k = n := by
  sorry

end OMA.S_oeis_a397656
