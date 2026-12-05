import Mathlib

/-!
# A375516: the last 4 digits of a(n), n >= 5, are not always 1200

Source: https://oeis.org/A375516
Credit: @ivillar

Status: false as stated (counterexample n = 10, observed by Rémy Sigrist in the entry: a(10) =
23554197523775043569951631809272942045755944094320810352530343995293765200 ends in 5200), kept as
the target of a disproof.

A375516 (offset 0, N. J. A. Sloane, Aug 19 2024): a(n) is the denominator of
Sum_{k = 1..n} 1 / (k*A374663(k)); data 1, 2, 4, 12, 48, 1200, 241200, 9696481200, ...
A374663 (offset 1): lexicographically earliest sequence of positive integers a(1), a(2), a(3), ...
such that for any n > 0, Sum_{k = 1..n} 1 / (k*a(k)) < 1; data 2, 2, 2, 4, 10, 201, 34458, ...

Comment of the entry: One might be led to conjecture that the last 4 digits of the numbers from
a(5) onwards are always 1200, but Rémy Sigrist has observed that this does not hold for a(10).

Formalization notes:
* A partial sum below 1 can always be extended (a large enough next term keeps the sum below 1),
  so the lexicographically earliest sequence is the greedy one: A374663(n+1) is the least positive
  integer a with S(n) + 1/((n+1) a) < 1, where S(n) = Sum_{k = 1..n} 1/(k*A374663(k)). `next n s`
  is that least a for the partial sum s (0 if there is none, which does not happen here), and `S`
  is the sequence of partial sums, as rationals.
* a(n) is the denominator of S(n) (`Rat.den`, the reduced denominator; a(0) = 1).
* `main` is the conjecture of the comment: a(n) == 1200 (mod 10^4) for every n >= 5.
-/

namespace OMA.S_oeis_a375516

open Classical in
/-- The least positive integer a with s + 1/((n+1) a) < 1 (0 if there is none). -/
noncomputable def next (n : ℕ) (s : ℚ) : ℕ :=
  if h : ∃ a : ℕ, 0 < a ∧ s + 1 / (((n : ℚ) + 1) * (a : ℚ)) < 1 then Nat.find h else 0

/-- S(n) = Sum_{k = 1..n} 1/(k*A374663(k)), with A374663(n+1) = next n (S n). -/
noncomputable def S : ℕ → ℚ
  | 0 => 0
  | n + 1 => S n + 1 / (((n : ℚ) + 1) * (next n (S n) : ℚ))

/-- A375516(n): the denominator of S(n). -/
noncomputable def a (n : ℕ) : ℕ := (S n).den

/-- The conjecture of the comment: the last 4 digits of a(n) are 1200 for every n >= 5. -/
theorem main : ∀ n : ℕ, 5 ≤ n → a n % 10000 = 1200 := by
  sorry

end OMA.S_oeis_a375516
