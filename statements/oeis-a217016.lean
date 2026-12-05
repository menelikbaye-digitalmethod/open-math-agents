import Mathlib

/-!
# OEIS A217016: least r > 1 without a Goldbach partition of 2r with prime(n)-smooth difference

Source: https://oeis.org/A217016
Credit: Sudharsan Rajendiran

A217016(n) (offset 1) is the least `r > 1` such that there is no Goldbach partition `2r = p + q`
(`p ≤ q` primes) whose difference `q - p` is prime(n)-smooth; equivalently, whenever `2r` is a sum of
two primes, their difference has a prime factor larger than prime(n). Data: 8, 24, 90, 210, 840,
10920, 13650, ... David Broadhurst conjectured (Sep 2012) that a(n) is itself prime(n)-smooth.

Conventions: prime(n) is `Nat.nth Nat.Prime (n - 1)` (so prime(1) = 2). A difference `0` (the
partition `2r = r + r` with `r` prime) counts as smooth, as in the OEIS PARI program (where
`factor(0)` gives the factor `0 ≤ p`); this is needed to reproduce the data (otherwise a(1) = 2).
A positive number `d` is `B`-smooth when every prime factor of `d` is `≤ B`. Since it is not known
in general that such an `r` exists, the conjecture is stated under the hypothesis that the defining
set is nonempty; then a(n) is its least element (`sInf`).
-/

namespace OMA.S_oeis_a217016

/-- prime(n), the n-th prime (1-indexed). -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- `d` is `B`-smooth in the sense used here: `d = 0`, or every prime factor of `d` is `≤ B`. -/
def SmoothDiff (B d : ℕ) : Prop := d = 0 ∨ ∀ q : ℕ, q.Prime → q ∣ d → q ≤ B

/-- The set of `r > 1` such that no Goldbach partition `2r = p + q` (`p ≤ q` primes) has
prime(n)-smooth difference `q - p`. -/
def S (n : ℕ) : Set ℕ :=
  {r | 1 < r ∧ ∀ p q : ℕ, p.Prime → q.Prime → p ≤ q → p + q = 2 * r → ¬ SmoothDiff (prime n) (q - p)}

/-- A217016(n): the least element of `S n`. -/
noncomputable def a (n : ℕ) : ℕ := sInf (S n)

/-- Broadhurst's conjecture: a(n) is prime(n)-smooth (whenever a(n) exists). -/
theorem main : ∀ n : ℕ, 1 ≤ n → (S n).Nonempty →
    ∀ q : ℕ, q.Prime → q ∣ a n → q ≤ prime n := by
  sorry

end OMA.S_oeis_a217016
