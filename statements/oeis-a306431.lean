import Mathlib

/-!
# OEIS A306431: least x > 1 with n x dividing 1 + Sum_{k=1..x-1} k^(x-1)

Source: https://oeis.org/A306431
Credit: Sudharsan Rajendiran

A306431(n) is the least number `x > 1` such that `n x` divides `1 + Sum_{k=1..x-1} k^(x-1)`. The
entry notes that for `n = 1` all solutions `x` of `x | 1 + Sum_{k=1..x-1} k^(x-1)` should be prime
numbers according to Giuga's conjecture, and that any `x` with `n x` (or `x^n`) dividing the sum
also divides it, so Giuga's conjecture would make every such `x` prime. We state Giuga's
conjecture in this form: every `x > 1` dividing `1 + Sum_{k=1..x-1} k^(x-1)` is prime.

Conventions: the sum `Sum_{k=1..x-1} k^(x-1)` is `∑ k ∈ Finset.Ico 1 x, k ^ (x - 1)` in `ℕ`.
-/

namespace OMA.S_oeis_a306431

/-- The quantity `1 + Sum_{k=1..x-1} k^(x-1)`. -/
def G (x : ℕ) : ℕ := 1 + ∑ k ∈ Finset.Ico 1 x, k ^ (x - 1)

theorem main : ∀ x : ℕ, 1 < x → x ∣ G x → x.Prime := by
  sorry

end OMA.S_oeis_a306431
