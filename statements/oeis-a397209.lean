import Mathlib

/-!
# A397209: a(n) is the smallest index k such that A397208(k) = n, or -1 if no such k exists.

Source: https://oeis.org/A397209
Credit: @citruscybersec

The conjecture on the A397209 page: every nonnegative integer occurs in A397208, i.e. the
value `-1` never appears in A397209.

A397208(k) is the number of primes `q < p = prime(k)` such that `(p + q)/4` is prime, with
offset `1` (so `prime(1) = 2`). As on the A397208 page, `(p + q)/4` being prime means that the
quotient is an integer prime, so `4 ∣ p + q` is part of the counting predicate. The definition
below matches the one used in the merged statement `statements/oeis-a397208.lean`, whose `main`
bundles this conjecture with a second one about the zero terms.
-/

namespace OMA.S_oeis_a397209

/-- The `k`-th prime, with the OEIS convention `prime 1 = 2`. -/
noncomputable def prime (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- A397208: the number of primes `q < prime k` for which `(prime k + q) / 4`
is an integer prime. -/
noncomputable def A397208 (k : ℕ) : ℕ :=
  ((Finset.range (prime k)).filter fun q =>
    q.Prime ∧ 4 ∣ prime k + q ∧ ((prime k + q) / 4).Prime).card

/-- Every nonnegative integer `n` occurs in A397208 at some index `k ≥ 1`
(equivalently, A397209(n) is never `-1`). -/
theorem main : ∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧ A397208 k = n := by
  sorry

end OMA.S_oeis_a397209
