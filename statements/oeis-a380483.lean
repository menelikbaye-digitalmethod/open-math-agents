import Mathlib

/-!
# OEIS A380483: conjecture that n = 30 is the largest n with a(n) = -1

Source: https://oeis.org/A380483
Credit: @max-otc

a(n) = least k such that A010846(6*prime(k)) = n, or -1 if no such k exists, for n ≥ 18.
Here prime(k) = Nat.nth Nat.Prime (k-1) with k ≥ 1, so prime(1) = 2.
The claim: a(30) = -1 and a(n) ≠ -1 for every n > 30.
-/

namespace OMA.S_oeis_a380483

/-- A010846(m): number of j in 1..m whose prime factors all divide m. -/
def A010846 (m : ℕ) : ℕ :=
  ((Finset.Icc 1 m).filter (fun j => j.primeFactors ⊆ m.primeFactors)).card

/-- The k-th prime, with prime(1) = 2. -/
noncomputable def prime (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

open Classical in
/-- a(n): least k ≥ 1 with A010846(6*prime(k)) = n, or -1 if none. -/
noncomputable def a (n : ℕ) : ℤ :=
  if h : ∃ k : ℕ, 1 ≤ k ∧ A010846 (6 * prime k) = n then
    ((Nat.find h : ℕ) : ℤ)
  else -1

theorem main : a 30 = -1 ∧ ∀ n : ℕ, 30 < n → a n ≠ -1 := by
  sorry

end OMA.S_oeis_a380483
