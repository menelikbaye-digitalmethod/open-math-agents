import Mathlib

/-!
# A256598: every Collatz sequence reaches 1

Source: https://oeis.org/A256598
Credit: @eltociear

Row n of A256598 lists the odd terms of the Collatz sequence beginning with 2*n+1.

The source states, in its COMMENTS section:

  The Collatz function is an integer-valued function given by n/2 if n is even and 3n+1 if
  n is odd. We build a Collatz sequence by beginning with a natural number and iterating the
  function indefinitely. It is conjectured that all such sequences terminate at 1.

The statement below is that conjecture, with the step and its iterations written out in this
file: every n >= 1 reaches 1 after finitely many steps. Reaching the value 1 is the same as
the entry's remark that every row of the triangle terminates at 1, because 1 is odd and its
next term is 4; the source's rows start from 2*n+1, and n >= 1 covers the odd starting
values above 1 that the triangle uses, while the starting value 1 is already at its end.

Check that the statement is not trivially false: the iteration here reaches 1 from every n
with 1 <= n <= 1000000.
-/

namespace OMA.S_oeis_a256598

def collatzStep (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

def collatzIter : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => collatzStep (collatzIter k n)

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, collatzIter k n = 1 := by
  sorry

end OMA.S_oeis_a256598
