import Mathlib

/-!
# OEIS A343480

[Source](https://oeis.org/A343480). The predicted asymptotics are for
[A343478](https://oeis.org/A343478) and [A343479](https://oeis.org/A343479).
See Esparza and Gehring, [arXiv:1810.08679](https://arxiv.org/abs/1810.08679).

The constant is nine times an Euler product over primes at least 5. For each
of the two prime sequences, the count up to `x` is predicted to be asymptotic
to half this constant times `x / (log x)^3`. The paper derives this prediction
from a generalized Hardy–Littlewood conjecture.
-/

namespace OMA.S_oeis_a343480

open scoped Topology

/-- A343478 counts distinct odd prime divisors of `p - 1` and distinct prime
divisors above 3 of `p + 1`. Both counts must equal one. -/
def GoodDistinct (p : ℕ) : Prop :=
  p.Prime ∧ p % 3 = 2 ∧
    ((p - 1).primeFactors.filter fun q => 2 < q).card = 1 ∧
    ((p + 1).primeFactors.filter fun q => 3 < q).card = 1

/-- A343479 applies the same tests with multiplicity. -/
def GoodWithMultiplicity (p : ℕ) : Prop :=
  p.Prime ∧ p % 3 = 2 ∧
    ((p - 1).primeFactorsList.filter fun q => 2 < q).length = 1 ∧
    ((p + 1).primeFactorsList.filter fun q => 3 < q).length = 1

noncomputable def singularSeries : ℝ :=
  9 * (∏' p : {q : ℕ // q.Prime ∧ 5 ≤ q},
    (1 - 3 / (p.val : ℝ)) / (1 - 1 / (p.val : ℝ)) ^ 3)

/-- The count up to `x` normalized by `x / (log x)^3`. -/
noncomputable def normalizedCount (isGood : ℕ → Prop) (x : ℕ) : ℝ := by
  classical
  exact (((Finset.range (x + 1)).filter isGood).card : ℝ) *
    Real.log (x : ℝ) ^ 3 / (x : ℝ)

theorem main :
    Filter.Tendsto (normalizedCount GoodDistinct) Filter.atTop (𝓝 (singularSeries / 2)) ∧
      Filter.Tendsto (normalizedCount GoodWithMultiplicity) Filter.atTop
        (𝓝 (singularSeries / 2)) := by
  sorry

end OMA.S_oeis_a343480
