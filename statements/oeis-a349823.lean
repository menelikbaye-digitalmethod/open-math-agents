import Mathlib

/-!
# OEIS A349823: first differences of A230624 are eventually divisible by every power of 2

Source: https://oeis.org/A349823
Credit: Sudharsan Rajendiran

A230624 lists the numbers `k` such that for every base `b >= 2` there is a number `m` with
`m + s_b(m) = k`, where `s_b(m)` is the sum of the base-`b` digits of `m`
(0, 2, 10, 14, 22, 38, ...). A349823(n) = A230624(n+1) - A230624(n) (offset 1).

N. J. A. Sloane (Dec 2021): it appears that, for any power of 2, from a certain point on, the
sequence is divisible by that power of 2.

Formalization: A230624(n) = `Nat.nth P (n - 1)` (offset 1, `Nat.nth` is 0-indexed), with the
digit sum `(Nat.digits b m).sum`. It is not known whether A230624 is infinite (as the entry for
A230624 says); the conjecture presupposes that the sequence of differences is infinite, so we
state it under the hypothesis that the set of terms is infinite (otherwise `Nat.nth` returns the
junk value 0 and the claim would be meaningless). The differences are taken in `ℤ`.
-/

namespace OMA.S_oeis_a349823

/-- The defining property of A230624: every base `b >= 2` has some `m` with `m + s_b(m) = k`. -/
def P (k : ℕ) : Prop := ∀ b : ℕ, 2 ≤ b → ∃ m : ℕ, m + (Nat.digits b m).sum = k

/-- A230624(n), offset 1. -/
noncomputable def A (n : ℕ) : ℕ := Nat.nth P (n - 1)

/-- A349823(n) = A230624(n+1) - A230624(n), offset 1. -/
noncomputable def a (n : ℕ) : ℤ := (A (n + 1) : ℤ) - (A n : ℤ)

theorem main : Set.Infinite {k : ℕ | P k} →
    ∀ e : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (2 : ℤ) ^ e ∣ a n := by
  sorry

end OMA.S_oeis_a349823
