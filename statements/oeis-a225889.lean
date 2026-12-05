import Mathlib

/-!
# A225889: Least prime p_m such that n = p_m-p_{m-1}+...+(-1)^(m-k)*p_k for some 0<k<m, where p_j denotes the j-th prime.

Source: https://oeis.org/A225889
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A225889 (Zhi-Wei Sun, May 19 2013), first sentence of
the comment: By a conjecture of the author, a(n) <= 2*n+2.2*sqrt(n), and moreover a(n) <=
n+4.6*sqrt(n) if n is odd.

Conventions:
* The sequence has offset 1 (data 3, 5, 7, 5, 7, 11, 13, 11, 11, 17, 19, 17, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* A representation of n is n = p_m - p_(m-1) + ... + (-1)^(m-k) p_k with 0 < k < m, p_j =
  prime(j), the alternating sum taken in `ℤ` over `Finset.Icc k m` (helper `alt`). a(n) is the
  least p_m over the representations; a(n) <= B holds exactly when some representation has p_m <=
  B. Both bounds are stated in `ℝ` with `Real.sqrt`; the range is n >= 1 (the offset).
-/

namespace OMA.S_oeis_a225889

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- p_m - p_(m-1) + ... + (-1)^(m-k) p_k. -/
noncomputable def alt (k m : ℕ) : ℤ := ∑ j ∈ Finset.Icc k m, (-1 : ℤ) ^ (m - j) * (pr j : ℤ)

/-- The conjecture recorded in A225889. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    (∃ k m : ℕ, 0 < k ∧ k < m ∧ alt k m = n ∧ (pr m : ℝ) ≤ 2 * n + 2.2 * Real.sqrt n) ∧
    (Odd n → ∃ k m : ℕ, 0 < k ∧ k < m ∧ alt k m = n ∧ (pr m : ℝ) ≤ n + 4.6 * Real.sqrt n) := by
  sorry

end OMA.S_oeis_a225889
