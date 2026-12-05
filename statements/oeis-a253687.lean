import Mathlib

/-!
# A253687: The total number of pentagons in a variant of pentagon expansion (side-to-side, two consecutive sides and one isolated side) after n iterations.

Source: https://oeis.org/A253687
Credit: @ivillar

Status: false as stated (counterexample n = 9: the right side is 171, but a(9) = 167), kept as
the target of a disproof.

Conjecture (Colin Barker, Jan 09 2015), in the formula section of A253687:
a(n) = 2*a(n-1)-a(n-2)+a(n-4)-2*a(n-5)+a(n-6) for n>7.

The sequence is due to Kival Ngaokrajang (Jan 09 2015); offset 1, data 1, 4, 10, 21, 39, 64, 94,
129, 167, 212, 262, ...

Formalization notes:
* The terms of the entry were computed by its PARI program (by the author of the sequence), and
  `a` follows that program: an increment `d n` (2, 3, 5, 7 for n = 2, 3, 4, 5, and for n ≥ 6
  periodic in n mod 4: 5, 3, 7, 5 for n ≡ 0, 1, 2, 3), a running sum `b n = 1 + d 2 + ... + d n`
  (the program's variable a), and a(n) = b 1 + ... + b n (the program's variable p). This
  reproduces all 50 terms of the data (n = 1..50). `a 0 = 0` and `b 0 = 0` are placeholders for
  the term the entry does not have; the recurrence for n > 7 only uses terms with index ≥ 2.
* The recurrence is stated in `ℤ` for every n > 7, as in the entry. On the data it holds for
  n = 8 and for every listed n ≥ 10, and fails at n = 9 (2*129 - 94 + 39 - 2*21 + 10 = 171,
  while a(9) = 167); Barker's empirical g.f. of the entry implies the recurrence only for n ≥ 10.
-/

namespace OMA.S_oeis_a253687

/-- The increment of the program at step n. -/
def d (n : ℕ) : ℕ :=
  if n < 3 then 2 else if n < 4 then 3 else if n < 5 then 5 else if n < 6 then 7
  else if n % 4 = 0 then 5 else if n % 4 = 1 then 3 else if n % 4 = 2 then 7 else 5

/-- The program's inner running sum (its variable `a`). -/
def b : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => b (n + 1) + d (n + 2)

/-- A253687(n): the program's outer running sum (its variable `p`). -/
def a : ℕ → ℕ
  | 0 => 0
  | n + 1 => a n + b (n + 1)

/-- Barker's recurrence for n > 7. -/
theorem main : ∀ n : ℕ, 7 < n →
    (a n : ℤ) = 2 * a (n - 1) - a (n - 2) + a (n - 4) - 2 * a (n - 5) + a (n - 6) := by
  sorry

end OMA.S_oeis_a253687
