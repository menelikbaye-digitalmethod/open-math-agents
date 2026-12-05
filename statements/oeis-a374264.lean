import Mathlib

/-!
# OEIS A374264: a(n) is never -1

Source: https://oeis.org/A374264
Credit: @max-otc

Claim: for every n ≥ 2 there is an m with A374167(m) = n, i.e. a(n) ≠ -1 (the smallest such m exists iff some such m exists).
Conventions: prime(m) = Nat.nth Nat.Prime (m-1) for m ≥ 1. A374167(m) is the largest k such that the binary digits of prime(m), read in base b, give a prime for all b in 2..k. It is computed as (least b ≥ 2 giving a non-prime) - 1. This least b always exists mathematically.
Not stated here: the explicit sequence a(n) with the value -1 is not defined. The statement is its equivalent form, existence of m.
-/

namespace OMA.S_oeis_a374264

/-- Value of the binary digits of `p` interpreted in base `b`. -/
def baseVal (p b : ℕ) : ℕ := Nat.ofDigits b (Nat.digits 2 p)

/-- A374167(m): largest k such that the binary representation of prime(m), read in every base b in 2..k, is prime. -/
noncomputable def A374167 (m : ℕ) : ℕ :=
  sInf {b : ℕ | 2 ≤ b ∧ ¬ (baseVal (Nat.nth Nat.Prime (m - 1)) b).Prime} - 1

/-- A374264 is never -1: every n ≥ 2 is a value of A374167 at some index m ≥ 1. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ∃ m : ℕ, 1 ≤ m ∧ A374167 m = n := by
  sorry

end OMA.S_oeis_a374264
