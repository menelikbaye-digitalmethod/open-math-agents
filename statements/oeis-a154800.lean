import Mathlib

/-!
# OEIS A154800: the pair of primes equidistant from and nearest to `n`

Source: https://oeis.org/A154800
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

Row `n ≥ 1` of this array is the pair of primes `(n - d, n + d)` equidistant from and nearest to
`n`, or the pair `(0, 0)` if there is no such pair. Read by rows, the sequence starts
`0, 0, 0, 0, 0, 0, 3, 5, 3, 7, 5, 7, 3, 11, …` (rows `1, 2, 3` are `(0, 0)`; row `4` is `(3, 5)`,
row `5` is `(3, 7)`, row `7` is `(3, 11)`). The entry states the conjecture: there are only six
`0`'s in this sequence.

Conventions:
* As the data show, the two primes are distinct and straddle `n`: `d ≥ 1` (row `5` is `(3, 7)`,
  not `(5, 5)`). A row that is not `(0, 0)` consists of two primes, so it contains no `0`; the
  six `0`'s are the rows `1, 2, 3` (`n - d ≥ 2` forces `n ≥ 3`, and `3 ± 1` are not both prime).
  Hence the conjecture says exactly that every row `n ≥ 4` is a genuine pair, i.e. there are
  primes `n - d` and `n + d` with `0 < d < n`.
-/

namespace OMA.S_oeis_a154800

/-- The conjecture stated in the entry: there are only six `0`'s, i.e. every `n ≥ 4` is the
midpoint of two distinct primes `n - d < n < n + d`. -/
theorem main : ∀ n : ℕ, 4 ≤ n → ∃ d : ℕ, 0 < d ∧ d < n ∧ (n - d).Prime ∧ (n + d).Prime := by
  sorry

end OMA.S_oeis_a154800
