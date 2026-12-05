import Mathlib

/-!
# A246783: Runs of equal values of np(t)

Source: https://oeis.org/A246783
-- Credit: @julianibarz

Statement:
a(n) is the smallest number m such that all the n numbers np(m+k-1), 0 < k < n+1,
are equal, where np(t) is the number of primes p with prime(t) < p < prime(t)^(1+1/t).
Conjecture: For every n, a(n) exists.

Conventions:
- Offset 1: n ranges over n >= 1; prime(1) = 2, written `Nat.nth Nat.Prime (t - 1)`.
- np(t) is A182134(t), defined for t >= 1; accordingly m ranges over m >= 1
  (the Mathematica program in the entry also searches from m = 1).
- The real condition p < q^(1+1/t) (q = prime(t), t >= 1) is stated exactly as the
  integer inequality p^t < q^(t+1). Since 1 + 1/t <= 2, every such p is below q^2,
  so filtering over the interval (q, q^2) loses nothing.
- a(n) exists iff some m >= 1 has the property (the least such m is then a(n)),
  so `main` asserts existence of such an m for every n >= 1.
- Sanity: np(1..5) = 1,1,1,1,2 (so a(1..4) = 1, a(5) > 1) and np(67) = 5 as in the entry.
-/

namespace OMA.S_oeis_a246783

/-- Number of primes `p` with `q < p < q^(1 + 1/t)`, written as `p^t < q^(t+1)`. -/
def npAt (q t : ℕ) : ℕ :=
  ((Finset.Ioo q (q ^ 2)).filter fun p => p ^ t < q ^ (t + 1) ∧ p.Prime).card

/-- `np t` (A182134), for `t >= 1`: primes strictly between `prime t` and `prime t ^ (1 + 1/t)`. -/
noncomputable def np (t : ℕ) : ℕ := npAt (Nat.nth Nat.Prime (t - 1)) t

/-- The `n` numbers `np (m + k - 1)`, `0 < k < n + 1`, are all equal. -/
def AllEq (n m : ℕ) : Prop := ∀ k : ℕ, 1 ≤ k → k ≤ n → np (m + k - 1) = np m

/-- A246783: the smallest `m >= 1` with `AllEq n m`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {m : ℕ | 1 ≤ m ∧ AllEq n m}

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 1 ≤ m ∧ AllEq n m := by
  sorry

end OMA.S_oeis_a246783
