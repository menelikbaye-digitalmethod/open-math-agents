import Mathlib

/-!
# Primes among sums of the first n primes: π_σ(n) ~ n / (2 ln n)

Source: https://mathoverflow.net/questions/434111

Credit: @max-otc

Claim: with s_n = p_1 + ... + p_n (sum of the first n primes), the number π_σ(n) of k ≤ n with s_k prime is asymptotically equivalent to n / (2 ln n) as n → ∞.
Conventions: primes are indexed from 1, so s_1 = 2, s_2 = 5, s_3 = 10. Since s_k is strictly increasing, counting the values s_k is the same as counting the indices k. ln is Real.log.
Not stated here: the heuristic arguments, and the questions about prior research.
-/

namespace OMA.S_mo_434111

/-- `s n` is the sum of the first `n` primes: `s 1 = 2`, `s 2 = 5`, `s 3 = 10`, `s 4 = 17`. -/
noncomputable def s (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, Nat.nth Nat.Prime i

/-- `piSigma n` is the number of `k` with `1 ≤ k ≤ n` such that `s k` is prime. -/
noncomputable def piSigma (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun k => Nat.Prime (s k))).card

theorem main :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (piSigma n : ℝ))
      (fun n : ℕ => (n : ℝ) / (2 * Real.log (n : ℝ))) := by
  sorry

end OMA.S_mo_434111
