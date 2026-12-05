import Mathlib

/-!
# A394782: a(n) is the largest prime of the form prime(n)#/d + d where p# denotes the product of all primes <= p and d divides prime(n)#.

Source: https://oeis.org/A394782
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A394782 (Alain Rocchelli, Apr 01 2026): Conjecture:
sequence is increasing (i.e., a(n+1) > a(n) for any n >= 1).

Conventions:
* The sequence has offset 1 (data 3, 7, 31, 211, 2311, 15017, 102107, 1616621, 22309297,
  3234846617, 200560490131, 3710369067407, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* prime(n)# is `primorial (pr n)` for n >= 1 (Mathlib `primorial m` is the product of the primes
  <= m). a(n) is the largest prime of the form prime(n)#/d + d with d | prime(n)# (the set is
  finite; the division is exact); the conjecture is stated for the greatest elements
  (`IsGreatest`) of consecutive sets.
-/

namespace OMA.S_oeis_a394782

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The primes of the form prime(n)#/d + d with d dividing prime(n)#. -/
def S (n : ℕ) : Set ℕ := {x : ℕ | x.Prime ∧ ∃ d : ℕ, d ∣ primorial (pr n) ∧ x =
    primorial (pr n) / d + d}

/-- The conjecture recorded in A394782. -/
theorem main : ∀ n x y : ℕ, 1 ≤ n → IsGreatest (S n) x → IsGreatest (S (n + 1)) y → x < y := by
  sorry

end OMA.S_oeis_a394782
