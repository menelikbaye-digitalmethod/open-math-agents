import Mathlib

/-!
# A176781: smallest prime `p` such that the concatenation `2 // 0...0 // p` is prime

Source: https://oeis.org/A176781
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A176781(n) (offset 0) is the smallest prime `prime(i)` such that the concatenation of 2, of `n`
zeros and of `prime(i)` is prime: 3, 11, 3, 17, 3, 3, 3, 11, 89, 41, 257, 3, ... If `p` is a
`d`-digit prime, the concatenation is `2 * 10^(n+d) + p`; for instance `2003` for `n = 2`,
`p = 3`.

Conjecture (OEIS comment): `prime(i) = 3` occurs infinitely often (at
`n = 0, 2, 4, 5, 6, 11, 15, 16, 21, 23, 34, 114, 119, ...`).

Formalization notes:
* The number of decimal digits of `p` is `(Nat.digits 10 p).length`, and `a n` is the least
  prime `p` (`sInf`) for which `2 * 10^(n + d) + p` is prime.
* The statement: the set of `n` with `a(n) = 3` is infinite. (Since `p = 2` always gives an
  even number, `a(n) = 3` exactly when `2 * 10^(n+1) + 3` is prime.)
-/

namespace OMA.S_oeis_a176781

/-- A176781(n): the smallest prime `p` such that `2`, `n` zeros and `p` concatenate to a prime. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ (2 * 10 ^ (n + (Nat.digits 10 p).length) + p).Prime}

/-- `a(n) = 3` for infinitely many `n`. -/
theorem main : {n : ℕ | a n = 3}.Infinite := by
  sorry

end OMA.S_oeis_a176781
