import Mathlib

/-!
# Conjectured terms `a(7)–a(12)` of A308247

Source: https://oeis.org/A308247
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the least positive integer that is not the difference of two `prime(n)`-smooth
numbers. Known: `5, 41, 281, 1849, 9007, 35803`. Conjecture: the next terms are
`158857, 681179, 2516509, 10772123, 51292187, 186323681` (otherwise they would give
ABC-triples of quality greater than 2).

Conventions:
* `prime(n)` is the `n`-th prime, `prime(1) = 2`, i.e. `Nat.nth Nat.Prime (n - 1)`.
* `q`-smooth numbers are the positive integers all of whose prime factors are `≤ q`, i.e.
  `Nat.smoothNumbers (q + 1)`. A difference of two such numbers is `x - y` with `x > y`.
-/

namespace OMA.S_oeis_a308247

/-- `a(n)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {d : ℕ | 0 < d ∧ ¬ ∃ x ∈ Nat.smoothNumbers (Nat.nth Nat.Prime (n - 1) + 1),
    ∃ y ∈ Nat.smoothNumbers (Nat.nth Nat.Prime (n - 1) + 1), x = y + d}

theorem main :
    a 7 = 158857 ∧ a 8 = 681179 ∧ a 9 = 2516509 ∧ a 10 = 10772123 ∧ a 11 = 51292187 ∧
      a 12 = 186323681 := by
  sorry

end OMA.S_oeis_a308247
