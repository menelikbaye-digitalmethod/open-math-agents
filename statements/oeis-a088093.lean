import Mathlib

/-!
# OEIS A088093: palindromes whose running concatenations are all prime

Source: https://oeis.org/A088093
Credit: Sudharsan Rajendiran

A088093: beginning with 2, each term is the smallest palindrome `≥` the previous term such that the
concatenation of all terms so far is prime (offset 1; data 2, 3, 3, 3, 3, 77, 121, 353, 1771, ...).
The entry (Amarnath Murthy, Sep 2003) conjectures (1) the sequence is infinite and (2) two successive
terms are not equal for `n > 5`. We state both: (1) as the greedy step never failing, i.e. for every
`n ≥ 1` some palindrome `m ≥ a(n)` makes the extended concatenation prime; (2) as
`∀ n > 5, a n ≠ a (n + 1)`.

Conventions: palindromes are taken in base 10 via `Nat.digits`. `st n = (a(n), C(n))` where `C(n)` is
the number whose decimal digits are the concatenation of `a(1), ..., a(n)`; appending `m` gives
`C * 10 ^ (number of digits of m) + m`. The greedy step uses `sInf` (which would give 0 if no
palindrome works, so conjecture (1) is exactly the statement that `sInf` is never taken of an empty
set). `a 0` is junk.
-/

namespace OMA.S_oeis_a088093

/-- Base-10 palindrome. -/
def IsPal (m : ℕ) : Prop := (Nat.digits 10 m).reverse = Nat.digits 10 m

/-- Decimal concatenation of `c` followed by `m`. -/
def cat (c m : ℕ) : ℕ := c * 10 ^ (Nat.digits 10 m).length + m

/-- The admissible next terms after last term `t` and running concatenation `c`. -/
def Adm (t c m : ℕ) : Prop := t ≤ m ∧ IsPal m ∧ (cat c m).Prime

/-- `st n = (a(n), C(n))` for `n ≥ 1` (`st 0` is a seed giving `a(1) = 2`). -/
noncomputable def st : ℕ → ℕ × ℕ
  | 0 => (2, 0)
  | 1 => (2, 2)
  | k + 2 =>
    let p := st (k + 1)
    let m := sInf {m | Adm p.1 p.2 m}
    (m, cat p.2 m)

/-- A088093(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (st n).1

theorem main :
    (∀ n : ℕ, 1 ≤ n → ∃ m, Adm (st n).1 (st n).2 m) ∧
      (∀ n : ℕ, 5 < n → a n ≠ a (n + 1)) := by
  sorry

end OMA.S_oeis_a088093
