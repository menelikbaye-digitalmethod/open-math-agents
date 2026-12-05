import Mathlib

/-!
# OEIS A107655: smallest m > 1 with phi(m) = d(m)^n

Source: https://oeis.org/A107655
Credit: Sudharsan Rajendiran

A107655(n) is the smallest number `m` greater than 1 such that `phi(m) = d(m)^n`, where `d(m)` is
the number of positive divisors of `m`; if there is no such `m`, `a(n) = 1` (offset 1). Max
Alekseyev conjectures (May 2010) that `A000005(a(n)) <= 12` for all `n`, i.e. `d(a(n)) <= 12`.

Conventions: `a n` is `Nat.find` of the existence statement when some `m > 1` works, and `1`
otherwise (under `open Classical`); `d m = (Nat.divisors m).card`, `phi = Nat.totient`.
-/

namespace OMA.S_oeis_a107655

open Classical in
/-- A107655(n). -/
noncomputable def a (n : ℕ) : ℕ :=
  if h : ∃ m : ℕ, 1 < m ∧ m.totient = (Nat.divisors m).card ^ n then Nat.find h else 1

theorem main : ∀ n : ℕ, 1 ≤ n → (Nat.divisors (a n)).card ≤ 12 := by
  sorry

end OMA.S_oeis_a107655
