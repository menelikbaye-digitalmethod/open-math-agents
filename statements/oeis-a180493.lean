import Mathlib

/-!
# OEIS A180493: n such that prime(n)! is divisible by A180491(prime(n))

Source: https://oeis.org/A180493
Credit: Sudharsan Rajendiran

A180493 lists the numbers `n` such that `prime(n)!` is divisible by `A180491(prime(n))`, where
`A180491(m)` is the product of the remainders of `m mod k` for `k = 2, 3, ..., m-1`. The listed terms
are 1, ..., 19, 21, ..., 27, 29, 30, 35, 38, 39, 40, 53. Robert G. Wilson v (Sep 2010, checked to 10000)
conjectured that the sequence is finite and all its terms are present; we state this as: for every
`n ≥ 1`, `n` is a term if and only if `n` is one of the listed numbers.

Conventions: `prime(n) = Nat.nth Nat.Prime (n - 1)` (so `prime(1) = 2`); the product over
`k ∈ [2, m-1]` is empty (equal to 1) for `m = 2`.
-/

namespace OMA.S_oeis_a180493

/-- A180491(m): the product of `m mod k` for `k = 2, 3, ..., m-1`. -/
def A180491 (m : ℕ) : ℕ :=
  ∏ k ∈ Finset.Ico 2 m, m % k

/-- prime(n) for `n ≥ 1`: the `n`-th prime, `prime(1) = 2`. -/
noncomputable def prime (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n - 1)

/-- The listed terms of A180493. -/
def listed : Finset ℕ :=
  Finset.Icc 1 19 ∪ Finset.Icc 21 27 ∪ {29, 30, 35, 38, 39, 40, 53}

theorem main :
    ∀ n : ℕ, 1 ≤ n → (A180491 (prime n) ∣ (prime n).factorial ↔ n ∈ listed) := by
  sorry

end OMA.S_oeis_a180493
