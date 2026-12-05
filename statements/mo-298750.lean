import Mathlib

/-!
# MO 298750: Closed set containing infinite arithmetic progressions of any gap

Source: https://mathoverflow.net/questions/298750
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

Let `A ⊆ [0, ∞)` contain infinite arithmetic progressions of any gap: for every `d > 0` there is
`t > 0` with `t + k d ∈ A` for all `k ∈ ℕ`. Molter and Yavicoli (2016) showed that such a set can
be `F_σ` with Hausdorff dimension zero, but their set is dense in some `[M, ∞)`, so it is not
closed. The question: does there exist a closed set of Hausdorff dimension zero with this
property? We state the affirmative answer.

Conventions:
* `A` is a subset of `ℝ` contained in `[0, ∞)`, closed in `ℝ`; Hausdorff dimension is Mathlib's
  `dimH`.
* `k` ranges over all natural numbers including `0` (this does not matter, as `t` can be shifted).
-/

namespace OMA.S_mo_298750

/-- There is a closed set `A ⊆ [0, ∞)` of Hausdorff dimension zero containing, for every gap
`d > 0`, an infinite arithmetic progression `t, t + d, t + 2d, …` with `t > 0`. -/
theorem main : ∃ A : Set ℝ, IsClosed A ∧ A ⊆ Set.Ici 0 ∧ dimH A = 0 ∧
    ∀ d : ℝ, 0 < d → ∃ t : ℝ, 0 < t ∧ ∀ k : ℕ, t + k * d ∈ A := by
  sorry

end OMA.S_mo_298750
