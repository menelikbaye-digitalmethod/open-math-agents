import Mathlib

/-!
# OEIS A241206: greatest `n`-digit prime with at least `n - 1` identical digits

Source: https://oeis.org/A241206
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the greatest `n`-digit prime having at least `n - 1` identical (decimal) digits
(offset 1: `7, 97, 997, 9949, 99991, 999979, 9999991, 99999989, …`). The entry states the
conjecture (C. Wu, 2015): each term consists of at least `n - 1` digits `9` and no digit `0`.

Conventions:
* Digits are decimal digits, `Nat.digits 10 p`; `p` has `n` digits when that list has length
  `n`, and it has at least `n - 1` identical digits when some digit occurs at least `n - 1`
  times in it.
* The conjecture is about the terms: whenever `p` is the greatest prime with `n` digits and at
  least `n - 1` identical digits (`n ≥ 1`), the digit `9` occurs at least `n - 1` times in `p`
  and the digit `0` does not occur.
-/

namespace OMA.S_oeis_a241206

/-- `p` is a prime with `n` decimal digits, at least `n - 1` of which are equal. -/
def IsCandidate (n p : ℕ) : Prop :=
  p.Prime ∧ (Nat.digits 10 p).length = n ∧ ∃ d : ℕ, n - 1 ≤ (Nat.digits 10 p).count d

/-- The conjecture stated in the entry: every term `a(n)` has at least `n - 1` digits `9` and no
digit `0`. -/
theorem main : ∀ n p : ℕ, 1 ≤ n → IsGreatest {q : ℕ | IsCandidate n q} p →
    n - 1 ≤ (Nat.digits 10 p).count 9 ∧ 0 ∉ Nat.digits 10 p := by
  sorry

end OMA.S_oeis_a241206
