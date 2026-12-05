import Mathlib

/-!
# A335038: Smallest number with exactly `n` Zuckerman divisors.

Source: https://oeis.org/A335038
Name: `a(n)` is the smallest number `m` with exactly `n` divisors that are
Zuckerman numbers, or `-1` if there is no such `m`.  A Zuckerman number is a
number divisible by the product of its decimal digits; the divisors `1` and
`m` itself (when `m` is Zuckerman) are counted.

Conjecture: `m` always exists, i.e. for every `n >= 1` some number has exactly
`n` Zuckerman divisors.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

The definition was simulated independently and reproduces the first 12 listed
terms `1, 2, 4, 6, 18, 12, 84, 24, 168, 72, 144, 360, ...`.  The body stays
`sorry`; a person reviews the translation before merging.
-/

namespace OMA.S_oeis_a335038

/-- `digitProduct n` is the product of the decimal digits of `n`; it is `0`
exactly when some digit is `0`. -/
def digitProduct (n : ℕ) : ℕ :=
  (Nat.digits 10 n).prod

/-- `zuckerman n` says that `n` is a Zuckerman number: the product of its
decimal digits is positive and divides `n`. -/
def zuckerman (n : ℕ) : Prop :=
  digitProduct n > 0 ∧ n % digitProduct n = 0

/-- `tauZuck m` is the number of divisors of `m` that are Zuckerman numbers. -/
noncomputable def tauZuck (m : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 m).filter (fun d => m % d = 0 ∧ zuckerman d)).card

/-- `a335038 n` is the least `m` with exactly `n` Zuckerman divisors, or `0` if
no such `m` exists. -/
noncomputable def a335038 (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ m, tauZuck m = n then Nat.find h else 0

/-- Conjecture: for every `n >= 1` the value `a(n)` exists (equivalently, it is
not the `0` used as the "no such number" marker). -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → a335038 n ≠ 0 := by
  sorry

end OMA.S_oeis_a335038
