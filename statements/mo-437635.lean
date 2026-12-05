import Mathlib

/-!
# Is every odd prime `q` of the form `x² + p y²` for some prime `p < q`?

Source: https://mathoverflow.net/questions/437635
Credit: @raphaelcharriez

Status: open question (MathOverflow, Stanley Yao Xiao, 2023-01-01; no answer).

For every odd prime `q`, do there exist a prime `p < q` and integers `x, y` with
$$x^2 + p y^2 = q\ ?$$

The question notes that every prime `q ≢ -1 (mod 3)` works (take `p = 3`, via the Eisenstein
integers), and that the forms of small class-number-one discriminants cover at least half of
the odd primes.

Formalization notes:
* Read literally, the question fails at `q = 5`: the only primes below `5` are `2` and `3`, and
  neither `x² + 2y² = 5` nor `x² + 3y² = 5` has an integer solution (a comment on the question
  points this out, and suggests allowing `x² + y²`). `q = 3` works (`1 + 2·1 = 3`). The comments
  report computer checks for every prime `5 < q < 10⁶`. `main` therefore states the question
  for `q > 5`, which is its only non-trivial reading; with `q = 5` included the statement
  would be refuted by a finite check.
* `x, y` range over `ℤ`; since only `x²` and `y²` occur this is the same as `ℕ`. `y = 0` is
  allowed but never helps, since `q` is not a square.
-/

namespace OMA.S_mo_437635

/-- The affirmative answer, for every prime `q > 5`: `q = x² + p y²` for a prime `p < q`. -/
theorem main : ∀ q : ℕ, q.Prime → 5 < q →
    ∃ p : ℕ, p.Prime ∧ p < q ∧ ∃ x y : ℤ, x ^ 2 + (p : ℤ) * y ^ 2 = q := by
  sorry

end OMA.S_mo_437635
