import Mathlib

/-!
# Upper bound on the number of subgroups of given index

Source: https://mathoverflow.net/questions/406928
(Miklos Schweitzer Competition 1996, Problem 4.)
Credit: @CydeWeys

In a finite group `G`, the number of subgroups of index `n` is at most
`n ^ (2 * log_2 |G|)`.
-/

namespace OMA.S_mo_406928

/-- In any finite group `G`, for every `n ≥ 1`, the number of subgroups of `G`
of index `n` is at most `n ^ (2 * Real.logb 2 (Nat.card G))`. -/
theorem main :
    ∀ {G : Type*} [Group G] [Finite G] (n : ℕ), 1 ≤ n →
      (Nat.card {H : Subgroup G | H.index = n} : ℝ) ≤
        (n : ℝ) ^ (2 * Real.logb 2 (Nat.card G)) := by
  sorry

end OMA.S_mo_406928
