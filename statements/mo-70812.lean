import Mathlib

/-!
# Method for variable substitution in multiple summation

Source: https://mathoverflow.net/questions/70812
Credit: @zarnab222-dev

The source gives, as an example of introducing the new index lambda = n + m - 2 mu, the identity
sum over n >= 0, m >= 0, 0 <= mu <= floor((m+n)/2) of f(n, m, mu, n+m-2mu) equals
sum over lambda >= 0, mu >= 0, 0 <= n <= 2mu+lambda of f(n, 2mu+lambda-n, mu, lambda).
This states that first identity, for every f with values in [0, infinity] (ENNReal), so that all
the iterated infinite sums are defined; this nonnegativity is the convention chosen here, the
source leaves convergence implicit. The inner finite sums are written over Finset.range, and the
natural-number subtractions never truncate on the summation ranges (2 mu <= m + n there, and
n <= 2 mu + lambda).
-/

namespace OMA.S_mo_70812

theorem main : ∀ f : ℕ → ℕ → ℕ → ℕ → ENNReal,
    (∑' n : ℕ, ∑' m : ℕ, ∑ μ ∈ Finset.range ((m + n) / 2 + 1), f n m μ (n + m - 2 * μ)) =
      ∑' l : ℕ, ∑' μ : ℕ, ∑ n ∈ Finset.range (2 * μ + l + 1), f n (2 * μ + l - n) μ l := by
  sorry

end OMA.S_mo_70812
