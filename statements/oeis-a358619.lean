import Mathlib

/-!
# OEIS A358619: first forward difference of A258037 takes values in {1, 2, 3}

Source: https://oeis.org/A358619

Credit: @max-otc

Claim: every term of A358619 (the first forward difference of A258037) lies in {1, 2, 3}.
Conventions: A258037 lists the k ≥ 1 with D(prime(k), k-1) > 0, where D is the (k-1)-st forward
difference taken at the first prime, i.e. sum_{i=0}^{k-1} (-1)^(k-1-i) C(k-1,i) prime(i+1).
This reading matches the listed data 1,2,3,5,7,9,... of A258037. Offset is 1 for both sequences,
and A358619(n) = A258037(n+1) - A258037(n) for n ≥ 1.
Not stated here: whether A258037 is infinite (the claim is only about the differences).
-/

namespace OMA.S_oeis_a358619

/-- The (k-1)-st forward difference of the primes, starting at prime(1) = 2, evaluated at its
first entry's top level: sum_{i=0}^{k-1} (-1)^(k-1-i) C(k-1,i) prime(i+1). -/
noncomputable def D (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range k, (-1 : ℤ) ^ (k - 1 - i) * ((k - 1).choose i : ℤ) * (Nat.nth Nat.Prime i : ℤ)

/-- Membership predicate for A258037: k ≥ 1 and D(prime(k), k-1) > 0. -/
noncomputable def P (k : ℕ) : Prop := 1 ≤ k ∧ 0 < D k

/-- A258037 with offset 1: the n-th number k with P k. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth P (n - 1)

/-- A358619 with offset 1: first forward difference of A258037. -/
noncomputable def b (n : ℕ) : ℤ := (a (n + 1) : ℤ) - (a n : ℤ)

theorem main : ∀ n : ℕ, 1 ≤ n → b n ∈ ({1, 2, 3} : Set ℤ) := by
  sorry

end OMA.S_oeis_a358619
