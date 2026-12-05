import Mathlib

/-!
# Kimberling's trace conjecture for OEIS A228469

Source: https://oeis.org/A228469

A228469 (offset 0): a(n) = 6*a(n-2) + a(n-4), where a(0) = 2, a(1) = 8, a(2) = 13, a(3) = 49.
Data 2, 8, 13, 49, 80, 302, 493, 1861, ...

Conjecture (Clark Kimberling, from the entry): a(n) is the least positive integer c for which
there is a positive integer b for which trace(b,c) consists of the first n letters of
01010101010101...

Trace (from the entry). With u(x,y) = (y, x mod y), v(x,y) = (y, y - (x mod y)) and
w(x,y) = min(u(x,y), v(x,y)), the trace of (x,y) records, at each application of w, 0 if
w = u and 1 otherwise, until a pair ( . , g) with g = gcd(x,y) is reached. Writing r = x mod y,
the step records 1 exactly when y - r < r (a tie records 0, since then w = u) and moves to
(y, min(r, y - r)); the trace ends when r = 0, i.e. when the second coordinate divides the first,
and that last exact division contributes no letter. This is `trace` below, the same definition
as in the merged statement of the sibling A228471. The entry's example: the chain
(18,13) -> (13,5) -> (5,2) -> (2,1) gives trace(18,13) = 010.

Reading (index alignment). The example says a(3) = 13 for the three-letter word 010, while the
offset 0 data have 13 as the term with index 2. So the term with OEIS index n is the least
denominator for the first n+1 letters (`word false n`), as in the sibling A228471. Taken
literally with n letters at index n the claim would already fail at index 0 (the empty trace is
realized with c = 1) and at index 1 (the word 0 is realized by 3/2, while a(1) = 8).
-/

namespace OMA.S_oeis_a228469

/-- Kimberling's trace. A tied nearest remainder records zero. The division with
zero remainder ends the trace and contributes no letter. -/
def trace (x y : ℕ) : List Bool :=
  if y = 0 ∨ x % y = 0 then [] else
    decide (y - x % y < x % y) :: trace y (min (x % y) (y - x % y))
termination_by y
decreasing_by
  apply lt_of_le_of_lt (min_le_left _ _)
  apply Nat.mod_lt
  omega

/-- The alternating word starting with `s`, with n+1 letters (`false` is 0, `true` is 1);
`word false n` is the first n+1 letters of 0101... -/
def word (s : Bool) : ℕ → List Bool
  | 0 => [s]
  | n+1 => s :: word (!s) n

/-- A228469: a(n) = 6*a(n-2) + a(n-4), a(0) = 2, a(1) = 8, a(2) = 13, a(3) = 49. -/
def a : ℕ → ℕ
  | 0 => 2
  | 1 => 8
  | 2 => 13
  | 3 => 49
  | n+4 => 6 * a (n+2) + a n

/-- The positive integers c for which some positive integer b has trace(b,c) = w. -/
def denominators (w : List Bool) : Set ℕ :=
  {c | 0 < c ∧ ∃ b : ℕ, 0 < b ∧ trace b c = w}

/-- The term with OEIS index n is the least positive c such that trace(b,c) is the first
n+1 letters of 0101... for some positive b. -/
theorem main : ∀ n : ℕ, IsLeast (denominators (word false n)) (a n) := by
  sorry

end OMA.S_oeis_a228469
