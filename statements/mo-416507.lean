import Mathlib

/-!
# Error term related to partial twin prime constant

Source: https://mathoverflow.net/questions/416507
Credit: @t1c1

Let `P_k` be the product of the first `k` primes. The question defines the partial twin prime
constant `Π₂(k) = ∏_{p > 2, p ∣ P_k} (p - 2)/(p - 1) · (1 - 1/p)⁻¹` and the averages
`(1/m) ∑_{j=1}^{m} ∏_{p ∣ j, p ∣ P_k, p > 2} (p - 1)/(p - 2)`, which equal `Π₂(k)⁻¹` exactly at
`m = P_k`. It asks for an estimate of the error `ε_k(m)` between the average and `Π₂(k)⁻¹`, and
whether the numerically observed bound `ε_k(m) = O(1/m)` can be proved. This file states that
bound for each fixed `k`: there is a constant `C`, which may depend on `k`, with
`|ε_k(m)| ≤ C/m` for every `m ≥ 1`.

Conventions: the primes are enumerated from `Nat.nth Nat.Prime 0 = 2`, so `P_k` is
`∏_{i < k} Nat.nth Nat.Prime i` (and `P_0 = 1`); the sum runs over the integers `1 ≤ j ≤ m`; all
quantities are real numbers.
-/

namespace OMA.S_mo_416507

/-- `P_k`, the product of the first `k` primes. -/
noncomputable def primeProd (k : ℕ) : ℕ := ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i

/-- The primes `p` with `p ∣ P_k` and `p > 2`. -/
noncomputable def oddPrimes (k : ℕ) : Finset ℕ := (primeProd k).primeFactors.filter (2 < ·)

/-- The summand `∏_{p ∣ j, p ∣ P_k, p > 2} (p - 1)/(p - 2)`. -/
noncomputable def f (k j : ℕ) : ℝ :=
  ∏ p ∈ (oddPrimes k).filter (· ∣ j), ((p : ℝ) - 1) / ((p : ℝ) - 2)

/-- The partial twin prime constant `Π₂(k) = ∏_{p > 2, p ∣ P_k} (p - 2)/(p - 1) · (1 - 1/p)⁻¹`. -/
noncomputable def twinConst (k : ℕ) : ℝ :=
  ∏ p ∈ oddPrimes k, ((p : ℝ) - 2) / ((p : ℝ) - 1) * (1 - 1 / (p : ℝ))⁻¹

/-- The error `ε_k(m) = (1/m) ∑_{j=1}^{m} f_k(j) - Π₂(k)⁻¹`. -/
noncomputable def eps (k m : ℕ) : ℝ :=
  (1 / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m, f k j - (twinConst k)⁻¹

theorem main : ∀ k : ℕ, ∃ C : ℝ, ∀ m : ℕ, 0 < m → |eps k m| ≤ C / m := by
  sorry

end OMA.S_mo_416507
