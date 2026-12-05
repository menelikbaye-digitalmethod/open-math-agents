import Mathlib

/-!
# A137876: a(n) = (nextprime(18*n) - prevprime(18*n))/2

Source: https://oeis.org/A137876
Credit: @gaudinfrederic

Comment (Zak Seidov, in the entry): "Note that a(n) cannot be 2 ... I conjecture
that all other values are possible".

Conjecture formalized here: every positive integer `m ≠ 2` occurs as `a n` for
some `n ≥ 1`. The informal addendum "a(n) ≡ 0 (mod 3) are (much) more abundant"
is a density remark, not part of the stated conjecture.

## Encoding

* `nextP m` is the smallest prime strictly greater than `m` (`sInf`, always
  attained since primes are unbounded); `prevP m` is the largest prime strictly
  smaller than `m` (`sSup`, `0` when `m ≤ 2`, a junk value outside the range
  `n ≥ 1` used by `main`).
* Offset `1`: `a n` is quantified for `n ≥ 1` (the OEIS data starts `a 1 = 1`,
  `a 2 = 3`, `a 3 = 3`, `a 4 = 1`, ...).
-/

namespace OMA.S_oeis_a137876

/-- The smallest prime strictly greater than `m`. -/
noncomputable def nextP (m : ℕ) : ℕ := sInf {p : ℕ | p.Prime ∧ m < p}

/-- The largest prime strictly smaller than `m` (`0` if none). -/
noncomputable def prevP (m : ℕ) : ℕ := sSup {p : ℕ | p.Prime ∧ p < m}

/-- `a n = (nextP (18 * n) - prevP (18 * n)) / 2`. -/
noncomputable def a (n : ℕ) : ℕ := (nextP (18 * n) - prevP (18 * n)) / 2

/-- The conjecture on A137876: every `m ≥ 1` other than `2` is a value of `a`. -/
theorem main : ∀ m : ℕ, 1 ≤ m → m ≠ 2 → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a137876
