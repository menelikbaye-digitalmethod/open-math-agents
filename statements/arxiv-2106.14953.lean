import Mathlib

/-!
# Powerfree sums of proper divisors

Source: https://arxiv.org/abs/2106.14953
Credit: @max-otc

Conjecture: for every integer k ≥ 2, 'n is k-th powerfree' iff 's(n) is k-th powerfree'
holds on a set of natural density 1, where s(n) is the sum of proper divisors of n.
Conventions: n is k-th powerfree iff n ≠ 0 and no prime p has p^k ∣ n. Density is the limit of
(count of n < N in the set) / N as N → ∞. The paper proves only k ≥ 4; the statement here is
the conjecture for all k ≥ 2.
-/

namespace OMA.S_arxiv_2106_14953

/-- `n` is k-th powerfree: nonzero and not divisible by the k-th power of any prime. -/
def Powerfree (k n : ℕ) : Prop := n ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ (p ^ k ∣ n)

/-- Sum of proper divisors of n. -/
def s (n : ℕ) : ℕ := ∑ d ∈ Nat.properDivisors n, d

theorem main : ∀ k : ℕ, 2 ≤ k →
    Filter.Tendsto
      (fun N : ℕ => (({n : ℕ | n < N ∧ (Powerfree k n ↔ Powerfree k (s n))}).ncard : ℝ) / N)
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_arxiv_2106_14953
