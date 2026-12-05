import Mathlib

/-!
# Growth rate of the maximum of signed divisor-sum prefixes

Source: https://mathoverflow.net/questions/390464

The alternative question asks for a growing lower bound on
$\max_{1 \leq N' \leq N} S_{N'}(\varepsilon_1,\ldots,\varepsilon_{N'})$.
Here $S_{N'}=|\sum_{n=1}^{N'} \varepsilon_n(N'\sigma_0(n)-\sigma_1(n))|$,
and $\sigma_k(n)$ is the sum of the $k$th powers of the positive divisors of $n$.

Formalization notes:
* `signedSum` is the integer before taking the absolute value. The range starts
  at zero and each summand uses index `j + 1`, so it uses exactly indices 1 through `N`.
* The coefficient multiplying the divisor count at cutoff `n` is `n` itself.
* The signs are given by an integer-valued function with values ±1 on indices 1 through
  `N`. The signs used at every smaller cutoff come from the same function.
* A lower bound for the finite maximum is expressed by a witness index in `Finset.Icc 1 N`.
* `main` asks whether a strictly increasing lower bound tending to infinity holds
  for every choice of signs and all sufficiently large `N`. A disproof would rule out
  such a uniform bound.
-/

namespace OMA.S_mo_390464

/-- The signed divisor sum before taking its absolute value. -/
def signedSum (ε : ℕ → ℤ) (N : ℕ) : ℤ :=
  ∑ j ∈ Finset.range N, ε (j + 1) *
    ((N : ℤ) * (ArithmeticFunction.sigma 0 (j + 1) : ℤ) -
      (ArithmeticFunction.sigma 1 (j + 1) : ℤ))

theorem main : ∃ b : ℕ → ℝ, StrictMono b ∧ Filter.Tendsto b Filter.atTop Filter.atTop ∧
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ ε : ℕ → ℤ,
      (∀ j ∈ Finset.Icc 1 N, ε j = 1 ∨ ε j = -1) →
      ∃ n ∈ Finset.Icc 1 N, b N ≤ (|signedSum ε n| : ℤ) := by
  sorry

end OMA.S_mo_390464
