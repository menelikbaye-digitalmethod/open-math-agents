import Mathlib

/-!
# OEIS A066743: Average Number of Divisors of n^2 + 1 of the Form k^2 + 1

Source: https://oeis.org/A066743
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

Let $a(n)$ be the number of integers $k \in \{1, 2, \ldots, n\}$ such that
$(k^2 + 1) \mid (n^2 + 1)$.

Conjecture: There exists a constant $c$ with $1 < c < 2$ such that
$$\frac{1}{n} \sum_{i=1}^{n} a(i) \sim c \log\log n \quad \text{as } n \to \infty.$$
-/

namespace OMA.S_oeis_a066743

/-- Number of `k ∈ {1, ..., n}` such that `(k^2 + 1) ∣ (n^2 + 1)`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun k => (k ^ 2 + 1) ∣ (n ^ 2 + 1))).card

theorem main :
    ∃ c : ℝ, 1 < c ∧ c < 2 ∧
      Filter.Tendsto
        (fun n : ℕ =>
          ((∑ i ∈ Finset.Icc 1 n, (a i : ℝ)) / (n : ℝ)) / Real.log (Real.log (n : ℝ)))
        Filter.atTop (nhds c) := by
  sorry

end OMA.S_oeis_a066743
