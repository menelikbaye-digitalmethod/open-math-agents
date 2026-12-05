import Mathlib

/-!
# A Collatz process with an optional division by 5

Source: https://math.stackexchange.com/questions/5038841
Credit: @ymontenegro

The source (current version of the question) asks: consider the same rules as the Collatz
conjecture, but with the additional rule that if a number is divisible by $5$, then we may choose
to divide it by $5$ if we wish. The rules are:
* for even numbers, we divide by $2$;
* for odd multiples of $5$, we may divide by $5$ if we wish, but we don't have to: if we choose
  not to, then we multiply by $3$ and add $1$;
* for everything else (odd numbers which are not multiples of $5$), we multiply by $3$ and add $1$.

If these are the rules, can we find a route for all starting numbers to end up at $1$?

Formalization notes:
* `Move m k` says that `k` is a number the rules allow after `m`. The last disjunct covers both
  the odd multiples of `5` that are not divided by `5` and the odd numbers that are not
  multiples of `5`.
* A route is a finite sequence of allowed moves, so "a route from `n` ends up at `1`" is
  `Relation.ReflTransGen Move n 1` (the starting number `1` needs no move).
* Starting numbers are the positive integers, as for the Collatz conjecture: `0` is even and is
  only sent to `0`, so it can never reach `1`.
* The affirmative answer is stated; a counterexample would disprove it.
-/

namespace OMA.S_mse_5038841

/-- One move allowed by the rules of the source. -/
def Move (m k : ℕ) : Prop :=
  (Even m ∧ k = m / 2) ∨ (Odd m ∧ 5 ∣ m ∧ k = m / 5) ∨ (Odd m ∧ k = 3 * m + 1)

/-- Every positive integer has a route of allowed moves that ends up at `1`. -/
theorem main : ∀ n : ℕ, 0 < n → Relation.ReflTransGen Move n 1 := by
  sorry

end OMA.S_mse_5038841
