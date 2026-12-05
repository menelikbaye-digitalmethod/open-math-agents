import Mathlib

/-!
# Euler's totient function and Riemann hypothesis

Source: https://mathoverflow.net/questions/311650
Credit: @LordMike

"Let $\omega(n)$ be the number of distinct prime factors of $n$. Then $N_k$ is the smallest number
$n$ satisfying $\omega(n)=k$. Consider the following step function
$$s=\sum_{k=1}^{\infty}k\chi_{(N_{k-1},N_k]}.$$
Question: Is RH equivalent to the following upper-bound?
$$\varphi(n)< \frac{n2^{s(n)-\omega(n)}}{e^{\gamma}\ln \ln n}, \text{ for } n>2.$$"
(Here $N_k$ is the product of the first $k$ primes, $N_0 = 1$, $\gamma$ is Euler's constant.)

Reading used here: the affirmative `RiemannHypothesis ↔ bound`. `s n` is the least `k` with
`n ≤ N_k` (equivalently `n ∈ (N_{k-1}, N_k]`), well defined for all `n ≥ 1`. The exponent
`s n - ω n` is taken in `ℤ` (it is in fact `≥ 0`), so no natural-number truncation occurs.
`n` ranges over natural numbers `> 2`, where `log (log n) > 0`.
-/

namespace OMA.S_mo_311650

/-- `s n`: the least `k` with `n ≤ N_k`, where `N_k` is the product of the first `k` primes. -/
noncomputable def s (n : ℕ) : ℕ := sInf {k | n ≤ ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i}

theorem main : RiemannHypothesis ↔ ∀ n : ℕ, 2 < n →
    (Nat.totient n : ℝ) < n * (2 : ℝ) ^ ((s n : ℤ) - n.primeFactors.card) /
      (Real.exp Real.eulerMascheroniConstant * Real.log (Real.log n)) := by
  sorry

end OMA.S_mo_311650
