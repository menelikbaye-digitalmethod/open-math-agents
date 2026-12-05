import Mathlib

/-!
# A Hardy–Littlewood-type inequality for primes `(n^2 - n + 4)/2`

Source: https://mathoverflow.net/questions/388795
Credit: @jarrettbranch

Let `f(n) = (n^2 - n + 4)/2` and, for positive integers `a < b`, let `C(a, b)` be the number of
primes of the form `f(n)` between (and including) `f(a)` and `f(b)`. The asker observes that *it
appears that `C(a, b) < C(1, b - a + 1) + 1`*, an analogue of the second Hardy–Littlewood conjecture,
and asks whether it can be proved.

Conventions:
* `f` is increasing on the positive integers, so `C(a, b)` counts the `n ∈ [a, b]` with `f(n)`
  prime (`n^2 - n + 4` is even, so `f(n)` is an integer).
* `main` states the inequality `C(a, b) ≤ C(1, b - a + 1)` for all `1 ≤ a < b`.
-/

namespace OMA.S_mo_388795

/-- `C(a, b)`. -/
def C (a b : ℕ) : ℕ := ((Finset.Icc a b).filter fun n => ((n ^ 2 - n + 4) / 2).Prime).card

/-- The observation of mo-388795. -/
theorem main : ∀ a b : ℕ, 1 ≤ a → a < b → C a b ≤ C 1 (b - a + 1) := by
  sorry

end OMA.S_mo_388795
