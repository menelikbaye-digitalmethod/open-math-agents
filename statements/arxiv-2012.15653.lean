import Mathlib

/-!
# Elementary identities for the Bernoulli numbers

Source: https://arxiv.org/abs/2012.15653 (Karine Beauchard, Jérémy Le Borgne, Frédéric Marbach,
*On expansions for nonlinear systems, error estimates and convergence issues*, Appendix
"Elementary numerical identities", the Lemma of the subsection "Bernoulli numbers")

> The Bernoulli numbers satisfy, for every n ≥ 2
> ∑_{k=0}^{n-1} binom(n,k) B_k = 0,
> ∑_{k=0}^{n} binom(n,k) B_k / (n+1−k) = 0,
> ∑_{k=0}^{n} B_{n−k} / ((n−k)! (k+2)!) = − B_{n+1} / (n+1)!.
> Moreover, the odd Bernoulli numbers except B_1 vanish and, for every n ≥ 1,
> B_{2n} = (−1)^{n+1} 2 (2n)! / (2π)^{2n} ζ(2n) ∼ (−1)^{n+1} 2 √(2πn) (n/π)^{2n},
> where ζ is the Riemann zeta function.

What is stated: all the exact claims of the lemma: the three identities (for every n ≥ 2, as in
the source), the vanishing of the odd Bernoulli numbers other than B_1, and the closed formula
B_{2n} = (−1)^{n+1} 2 (2n)! ζ(2n) / (2π)^{2n} for every n ≥ 1. The final asymptotic equivalence
(the `∼` part of the last display) is NOT stated here; only the equality with the zeta value is.

Conventions: the paper defines B_n by z / (e^z − 1) = ∑ B_n z^n / n! (so B_1 = −1/2); this is
Mathlib's `bernoulli : ℕ → ℚ` (see `bernoulliPowerSeries_mul_exp_sub_one`). binom(n,k) is
`Nat.choose n k`, sums ∑_{k=0}^{m} are over `Finset.range (m + 1)`, and ζ is `riemannZeta`
(evaluated at the complex number 2n). The first three identities are equalities in ℚ, the last
one in ℂ.
-/

namespace OMA.S_arxiv_2012_15653

open Finset

theorem main :
    (∀ n : ℕ, 2 ≤ n → ∑ k ∈ range n, (n.choose k : ℚ) * bernoulli k = 0) ∧
    (∀ n : ℕ, 2 ≤ n →
      ∑ k ∈ range (n + 1), (n.choose k : ℚ) * bernoulli k / ((n : ℚ) + 1 - k) = 0) ∧
    (∀ n : ℕ, 2 ≤ n →
      ∑ k ∈ range (n + 1), bernoulli (n - k) / (((n - k).factorial : ℚ) * (k + 2).factorial) =
        - bernoulli (n + 1) / ((n + 1).factorial : ℚ)) ∧
    (∀ n : ℕ, Odd n → n ≠ 1 → bernoulli n = 0) ∧
    (∀ n : ℕ, 1 ≤ n →
      (bernoulli (2 * n) : ℂ) =
        (-1) ^ (n + 1) * 2 * ((2 * n).factorial : ℂ) / (2 * (Real.pi : ℂ)) ^ (2 * n) *
          riemannZeta (2 * n)) := by
  sorry

end OMA.S_arxiv_2012_15653
