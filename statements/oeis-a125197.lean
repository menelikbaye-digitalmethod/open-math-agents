import Mathlib

/-!
# A125197: `n` such that pre- and post-concatenating `7`, `13` and
`31` gives six primes

Source: https://oeis.org/A125197
Credit: @gaudinfrederic

Definition (OEIS): "Numbers such that pre- and post-concatenating 7,
13 and 31 results in six primes."

Comment (verbatim in the entry): "It is conjectured that 7, 13 and 31
is the only triple with this property."

`main` states the conjecture: among triples of primes `a < b < c`,
only `(7, 13, 31)` admits an `n ≥ 1` for which all six
concatenations `an, na, bn, nb, cn, nc` are prime.

## Encoding

* `cat x y` is decimal concatenation: the digits of `x` followed by
  those of `y`, i.e. `x * 10 ^ (digits of y) + y`.
-/

namespace OMA.S_oeis_a125197

/-- Decimal concatenation of `x` and `y`: digits of `x` followed by
digits of `y`. -/
def cat (x y : ℕ) : ℕ := x * 10 ^ (Nat.digits 10 y).length + y

/-- The conjecture recorded in A125197: `(7, 13, 31)` is the only
triple of primes `a < b < c` for which some `n ≥ 1` makes all six
concatenations `an, na, bn, nb, cn, nc` prime. -/
theorem main :
    ∀ a b c : ℕ, a.Prime → b.Prime → c.Prime → a < b → b < c →
      (∃ n : ℕ, 0 < n ∧
        (cat a n).Prime ∧ (cat n a).Prime ∧
        (cat b n).Prime ∧ (cat n b).Prime ∧
        (cat c n).Prime ∧ (cat n c).Prime) →
      a = 7 ∧ b = 13 ∧ c = 31 := by
  sorry

end OMA.S_oeis_a125197
