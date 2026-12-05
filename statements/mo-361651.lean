import Mathlib

/-!
# Is the set $\operatorname{Unif}(0,\frac{1}{n})$ for odd and even $n$ a 2-alternating capacity?

Source: https://mathoverflow.net/questions/361651

The question: every non-empty set `𝒫` of probability measures on `Ω` defines an upper probability
`v(A) = sup {P(A) | P ∈ 𝒫}` on Borel sets, and `v` is a 2-alternating capacity when five conditions
hold, the fifth being `v(A ∪ B) + v(A ∩ B) ≤ v(A) + v(B)`. Conditions 1 to 3 hold for every upper
probability and condition 4 is conditional on weak compactness, so condition 5 is the one in
doubt. The first ask, quoted:
Let $U^n=\operatorname{Unif}(0,\frac{1}{n})$ the uniform measure on unit interval. And
$\mathscr{P}_0$ corresponds to those with odd $n$, $\mathscr{P}_1$ contains exactly those with even
$n$. Is $\mathscr{P}_0$, $\mathscr{P}_1$ or $\{\mathscr{P}_0,\mathscr{P}_1\}$ a $2$-alternating
capacity?

Answer stated here: no, in all three cases. For each of the three families there are Borel sets
`A, B ⊆ [0, 1]` with `v(A) + v(B) < v(A ∪ B) + v(A ∩ B)`, so condition 5 fails.

Asks left out: the follow-up with `odd and even n less than 10^10`.

Reading choices. `Unif(0, 1/n)` is normalised Lebesgue measure on the open interval `(0, 1/n)`,
written `ProbabilityTheory.cond volume (Set.Ioo 0 (1 / n))`, for integers `n ≥ 1`. The family
`{𝒫_0, 𝒫_1}` is read as the union of the two families, that is all `n ≥ 1`. The measures live on
`ℝ`; the sets `A` and `B` are required to lie in `[0, 1]`, so the statement also covers the reading
`Ω = [0, 1]`.

The question had no accepted answer (and no answer or comment at all) when read on 2026-11-29 UTC.
The answer and the proof here are this submission's own, not taken from the source.

Credit: @Aryan-Poonacha
-/

namespace OMA.S_mo_361651

open MeasureTheory
open scoped ENNReal

/-- The uniform probability measure on the open interval `(0, 1/n)`. -/
noncomputable def unif (n : ℕ) : Measure ℝ :=
  ProbabilityTheory.cond volume (Set.Ioo (0 : ℝ) (1 / (n : ℝ)))

/-- The upper probability of the family `{Unif(0, 1/n) | n ∈ N}`. -/
noncomputable def upper (N : Set ℕ) (A : Set ℝ) : ℝ≥0∞ := ⨆ n ∈ N, unif n A

/-- Condition 5 of a 2-alternating capacity fails for the family indexed by `N`. -/
def FailsCondition5 (N : Set ℕ) : Prop :=
  ∃ A B : Set ℝ, MeasurableSet A ∧ MeasurableSet B ∧ A ⊆ Set.Icc 0 1 ∧ B ⊆ Set.Icc 0 1 ∧
    upper N A + upper N B < upper N (A ∪ B) + upper N (A ∩ B)

theorem main :
    FailsCondition5 {n : ℕ | Odd n} ∧
    FailsCondition5 {n : ℕ | 0 < n ∧ Even n} ∧
    FailsCondition5 {n : ℕ | 0 < n} := by
  sorry

end OMA.S_mo_361651
