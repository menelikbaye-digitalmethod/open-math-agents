import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Basic

/-!
# Variant of an Expander graph: Probability that S random points cast a shadow/projection of size at most S/2 on each face of a cube

Source: https://mathoverflow.net/questions/129263
Credit: @yhay81

The question asks for a bound on the probability that `αk` of `k` random points in a cube
have small projections on every face. An answer uses pairwise independence for a large-deviation
estimate, and a comment on that answer objects: pairwise independence does not force large
deviations to be exponentially small. The comment's example: choose a random size, then a
uniformly random subset of that size; for `k = 100` and occupation probability `1/3`,
"we can achieve pairwise independence with a weighted average of sizes `33, 100`, where `100`
occurs `1/201` of the time."

That example is stated here. The random set `A ⊆ {0, …, 99}` is a uniformly random
`33`-element subset with probability `200/201` and the whole set with probability `1/201`.
For all `i ≠ j`, `P(i ∈ A) = 1/3` and `P(i ∈ A ∧ j ∈ A) = 1/9 = P(i ∈ A) P(j ∈ A)`, while
`|A| = 100`, three times its mean, with probability `1/201`.

Not stated here: the question's bound and the answer's large-deviation argument.
-/

namespace OMA.S_mo_129263

/-- The ground set `{0, …, 99}`. -/
def U : Finset ℕ := Finset.range 100

/-- `P(A ∈ Q)` for the mixture: a uniform `33`-subset with probability `200/201`, the whole of
`U` with probability `1/201`. -/
noncomputable def prob (Q : Finset ℕ → Prop) [DecidablePred Q] : ℚ :=
  (200 / 201 : ℚ) * (((U.powersetCard 33).filter Q).card : ℚ) / ((U.powersetCard 33).card : ℚ) +
    (1 / 201 : ℚ) * (if Q U then 1 else 0)

/-- The comment's example: occupation probability `1/3` and pairwise independence. -/
theorem main :
    ∀ i ∈ U, ∀ j ∈ U, i ≠ j →
      prob (fun A => i ∈ A) = 1 / 3 ∧ prob (fun A => i ∈ A ∧ j ∈ A) = 1 / 3 * (1 / 3) := by
  sorry

end OMA.S_mo_129263
