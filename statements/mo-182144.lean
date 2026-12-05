import Mathlib

/-!
# Characterization of a subset of [0,1] III

Source: https://mathoverflow.net/questions/182144
Credit: @CodeGolf

Let `T ⊆ [0,1]` be closed in the lower limit (Sorgenfrey) topology, i.e. whenever `t_n ∈ T`,
`t_n ≥ t` and `t_n → t`, then `t ∈ T`. Let `T_c ⊆ T` be the set of condensation points of `T`
for the lower limit topology, i.e. the points `t ∈ T` all of whose neighborhoods contain
uncountably many points of `T`. Question: is `T \ T_c` always at most countable?

Formalization notes:
* The basic lower limit neighborhoods of `t` are the intervals `[t, t + ε)` with `ε > 0`, so
  `t ∈ T` is a condensation point iff `[t, t + ε) ∩ T` is uncountable for every `ε > 0`.
* Closedness in the lower limit topology is stated with sequences, as in the question.
* The claim formalized is the affirmative answer: `T \ T_c` is countable.
-/

namespace OMA.S_mo_182144

/-- For `T ⊆ [0,1]` closed in the lower limit topology, all but countably many points of `T` are
condensation points of `T` in the lower limit topology. -/
theorem main : ∀ T : Set ℝ, T ⊆ Set.Icc 0 1 →
    (∀ (u : ℕ → ℝ) (t : ℝ), (∀ n, u n ∈ T) → (∀ n, t ≤ u n) →
      Filter.Tendsto u Filter.atTop (nhds t) → t ∈ T) →
    (T \ {t | ∀ ε : ℝ, 0 < ε → ¬ (Set.Ico t (t + ε) ∩ T).Countable}).Countable := by
  sorry

end OMA.S_mo_182144
