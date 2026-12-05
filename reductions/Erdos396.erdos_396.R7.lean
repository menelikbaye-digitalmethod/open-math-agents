import FormalConjectures.ErdosProblems.«396»

/-!
# Erdős 396: Legendre base-`p` digit-sum reduction

Legendre's formula `(p - 1) * v_p(n!) = n - s_p(n)` expresses the `p`-adic valuation of the
central binomial coefficient directly in terms of base-`p` digit sums:
`(p - 1) * v_p(C(2n, n)) = 2 * s_p(n) - s_p(2n)`.

We split `Erdos396.erdos_396` into:
1. `H1`: Legendre's exact digit-sum divisibility criterion — for any `k < n`, if every prime
   `p ≤ n` satisfies `(p - 1) * ∑_{i ≤ k} v_p(n - i) + s_p(2n) ≤ 2 * s_p(n)`, then
   `Nat.descFactorial n (k + 1) ∣ Nat.centralBinom n`.
2. `H2`: the base-`p` digit-sum existence core — for every `k`, there exists `n > k` satisfying
   the digit-sum inequality at every prime `p ≤ n`.

`H2` is strictly equivalent to `Erdos396.erdos_396` (since every prime factor of
`descFactorial n (k + 1)` is `≤ n` and `(p - 1) * v_p(C(2n, n)) = 2 * s_p(n) - s_p(2n)`),
recasting Erdős Problem 396 cleanly as a base-`p` digit-sum excess problem.
-/

namespace OMA.R_Erdos396_erdos_396_R7

open Finset

/-- Legendre base-`p` digit-sum divisibility criterion for `descFactorial n (k + 1) ∣ centralBinom n`. -/
def H1 : Prop :=
  ∀ k n : ℕ, k < n →
    (∀ p : ℕ, p.Prime → p ≤ n →
      (p - 1) * (∑ i ∈ Finset.range (k + 1), padicValNat p (n - i)) +
        (Nat.digits p (2 * n)).sum ≤ 2 * (Nat.digits p n).sum) →
    Nat.descFactorial n (k + 1) ∣ Nat.centralBinom n

/-- Base-`p` digit-sum excess core for Erdős Problem 396. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧
    ∀ p : ℕ, p.Prime → p ≤ n →
      (p - 1) * (∑ i ∈ Finset.range (k + 1), padicValNat p (n - i)) +
        (Nat.digits p (2 * n)).sum ≤ 2 * (Nat.digits p n).sum

theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  intro h1 h2 k
  obtain ⟨n, hkn, hdig⟩ := h2 k
  exact ⟨n, h1 k n hkn hdig⟩

end OMA.R_Erdos396_erdos_396_R7
