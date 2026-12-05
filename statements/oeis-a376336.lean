import Mathlib

/-!
# A376336: Least positive integer m such that tau(m) is divisible by n, where the Ramanujan tau function is given by A000594.

Source: https://oeis.org/A376336
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A376336 (Zhi-Wei Sun, Dec 22 2024): Conjecture: a(n)
exists for any positive integer n. Moreover, a(n) <= n^2 for all n > 0.

Conventions:
* The sequence has offset 1 (data 1, 2, 2, 2, 5, 2, 3, 2, 3, 5, 8, 2, ...).
* The Ramanujan tau function is given by its definition q*Product_(k>=1) (1-q^k)^24 = Sum_(m>=1)
  tau(m) q^m: tau(m) is the coefficient of X^(m-1) in the polynomial Product_(k=1..m) (1 - X^k)^24
  over ℤ (factors with k > m do not affect that coefficient); this is the helper `tau`.
* Both sentences together say that for every n > 0 some m with 1 <= m <= n^2 has n dividing tau(m)
  (the least such m is a(n)); this is what is stated.
-/

namespace OMA.S_oeis_a376336

open Polynomial in
/-- Ramanujan's tau function: the coefficient of q^m in q * Product_(k>=1) (1 - q^k)^24. -/
noncomputable def tau (m : ℕ) : ℤ :=
  (∏ k ∈ Finset.Icc 1 m, (1 - X ^ k : ℤ[X]) ^ 24).coeff (m - 1)

/-- The conjecture recorded in A376336. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧ (n : ℤ) ∣ tau m := by
  sorry

end OMA.S_oeis_a376336
