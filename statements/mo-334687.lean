import Mathlib

/-!
# Number f(x) whose base 3 representation is the binary representation of x

Source: https://mathoverflow.net/questions/334687
Credit: @JeremyDevs

Question (MathOverflow 334687, 2019). For any natural number `x`, let `f(x)` be the natural
number whose representation in base `3` is the same as the binary representation of `x` (for
instance `f(5) = 10` because `5 = 101_2` and `101_3 = 10`). Are there infinitely many `x` such
that `f(x)` is a multiple of `x`? (Further questions on odd such `x` and on bounds are not
formalized.)

`main` states the affirmative answer to the first question.

Conventions:
* `f x = Nat.ofDigits 3 (Nat.digits 2 x)`; only positive `x` are counted.
-/

namespace OMA.S_mo_334687

/-- `f(x)`: read the binary digits of `x` in base `3`. -/
def f (x : ℕ) : ℕ := Nat.ofDigits 3 (Nat.digits 2 x)

/-- There are infinitely many `x` such that `f(x)` is a multiple of `x`. -/
theorem main : Set.Infinite {x : ℕ | 0 < x ∧ x ∣ f x} := by
  sorry

end OMA.S_mo_334687
