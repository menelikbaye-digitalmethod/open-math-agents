import Mathlib

/-!
# An irrational density of normal subgroups

Source: https://mathoverflow.net/questions/512552

For an infinite group, compare the number of normal subgroups of index at most
`k` with the total number of subgroups of index at most `k`. The post asks
which limits of this ratio are possible and explicitly asks about `√2 / 2`.
We state that instance, requiring finite counts at each cutoff so the ratios
are defined as ordinary real numbers.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_512552

open Filter
open scoped Topology

/-- Subgroups of finite index at most the cutoff. -/
abbrev BoundedIndex (G : Type*) [Group G] (k : ℕ) :=
  {H : Subgroup G // H.FiniteIndex ∧ H.index ≤ k}

theorem main :
    ∃ (G : Type) (groupG : Group G),
      letI := groupG
      Infinite G ∧ (∀ k : ℕ, Finite (BoundedIndex G k)) ∧
        Tendsto
          (fun k : ℕ =>
            (Nat.card {H : BoundedIndex G k // H.val.Normal} : ℝ) /
              (Nat.card (BoundedIndex G k) : ℝ))
          atTop (𝓝 (Real.sqrt 2 / 2)) := by
  sorry

end OMA.S_mo_512552
