import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Defs

/-!
Marshall and Shin, Section 8.2, displayed orbit-count identity
in the proof of the unramified invariant-dimension bound.
https://arxiv.org/abs/1804.05047

The residue-field size is q and a is the length of the quotient on
which the norm-one units act. Index i represents the layer t = i + 1.
-/

open scoped BigOperators

namespace OMA.S_arxiv_1804_05047

theorem main : ∀ (q a : ℕ), 1 < q →
    1 + (∑ i ∈ Finset.range a,
      (((q : ℚ) ^ 2 - 1) * (q : ℚ) ^ (2 * i)) /
        (((q : ℚ) + 1) * (q : ℚ) ^ i)) =
    1 + (∑ i ∈ Finset.range a, ((q : ℚ) - 1) * (q : ℚ) ^ i) ∧
    1 + (∑ i ∈ Finset.range a, ((q : ℚ) - 1) * (q : ℚ) ^ i) = (q : ℚ) ^ a := by
  sorry

end OMA.S_arxiv_1804_05047
