import OMAStatements.S_oeis_a285493
import Mathlib

-- Credit: @SebasBlackburn

/-!
# Reduction R1 for `oeis-a285493`

`OMA.S_oeis_a285493.main` states that any greedy midpoint-distinct sequence `a` is a bijection
from the positive integers onto the positive integers. `Set.BijOn` is the conjunction of
`MapsTo`, `InjOn` and `SurjOn`.

* `H1`: the two routine halves. `Spec` forces `0 < a n` at every `n ≥ 1` (`MapsTo`), and it
  forces the values to be pairwise distinct on the positive integers (`InjOn`, because at step
  `n` all earlier values are excluded). This part is provable directly from `Spec`.
* `H2`: the open core. Surjectivity: every positive integer eventually appears. This is the
  greedy-permutation question with no known proof technique (same family as the Kagey/Sigrist
  distinct-distance permutations).
-/

namespace OMA.R_oeis_a285493_R1

open OMA.S_oeis_a285493

/-- The routine half of the statement: `Spec` gives positivity of every value and injectivity of
the enumeration of the positive integers. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, Spec a →
    Set.MapsTo a {n | 0 < n} {k | 0 < k} ∧ Set.InjOn a {n | 0 < n}

/-- The open core: the greedy sequence hits every positive integer. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, Spec a → Set.SurjOn a {n | 0 < n} {k | 0 < k}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a285493.main := by
  intro h1 h2 a ha
  show Set.MapsTo a {n | 0 < n} {k | 0 < k} ∧ Set.InjOn a {n | 0 < n}
    ∧ Set.SurjOn a {n | 0 < n} {k | 0 < k}
  exact ⟨(h1 a ha).1, (h1 a ha).2, h2 a ha⟩

end OMA.R_oeis_a285493_R1
