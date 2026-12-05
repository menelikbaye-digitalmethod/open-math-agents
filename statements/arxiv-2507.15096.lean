import Mathlib

/-!
# The cyclic translation sum in the Cremona dimension construction

Igor Dolgachev, *The essential and Cremona dimensions of a group*,
the summation identity in the proof of Proposition 8.1.
https://arxiv.org/abs/2507.15096

Over a field of characteristic p, let P(x, y) be the product of x + j y
for j from 0 through p − 2. The sum of P(x + i y, y) over all p
translates is the negative of y raised to the power p − 1.
-/

namespace OMA.S_arxiv_2507_15096

open scoped BigOperators

theorem main : ∀ (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [CharP K p] (x y : K),
    (∑ i ∈ Finset.range p, ∏ j ∈ Finset.range (p - 1), (x + (i : K) * y + (j : K) * y)) =
      -(y ^ (p - 1)) := by
  sorry

end OMA.S_arxiv_2507_15096
