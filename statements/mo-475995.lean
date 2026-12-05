import Mathlib

/-!
# Conditional convergence of sums over infinite sets

Source: https://mathoverflow.net/questions/475995
Credit: @bry789123-star

The post opens with the Riemann rearrangement theorem: if the real series
`sum_{n=0}^infty x_n` converges conditionally and `x` is a real number, then there is a
bijection `psi : N -> N` with `sum_{n=0}^infty x_{psi(n)} = x`. Conditional convergence is not
defined in the post; we use its standard meaning: the partial sums converge, but the series
does not converge absolutely (`|x_n|` is not summable). Series sums are limits of partial sums.
The terms are called `a` here (the post writes both `x_n` and `a_{psi(n)}` for them).
The post's actual question (literature on conditionally convergent sums over infinite
index sets) is not what is stated here.
-/

namespace OMA.S_mo_475995

theorem main : ∀ (a : ℕ → ℝ),
    (∃ L : ℝ, Filter.Tendsto (fun n => ∑ i ∈ Finset.range n, a i) Filter.atTop (nhds L)) →
    ¬ Summable (fun n => |a n|) →
    ∀ x : ℝ, ∃ ψ : ℕ → ℕ, Function.Bijective ψ ∧
      Filter.Tendsto (fun n => ∑ i ∈ Finset.range n, a (ψ i)) Filter.atTop (nhds x) := by
  sorry

end OMA.S_mo_475995
