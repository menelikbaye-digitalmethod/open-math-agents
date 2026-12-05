import Mathlib

/-!
# Covering with a family that partially covers every subset: the greedy `O(log n)` bound

Source: https://mathoverflow.net/questions/467955
Credit: @yhay81

Let `X` be an `n`-element set and `𝓕` a family of subsets of `X` such that for every
`Y ⊆ X` some `F ∈ 𝓕` has `|F ∩ Y| ≥ 0.01 |Y|`. The question asks how few members of `𝓕`
are needed to cover `X`, in terms of `n`. It first states that `t = O(log n)` members always
suffice, by a greedy algorithm that repeatedly picks a member covering a `0.01` fraction of the
still uncovered elements.

That upper bound is stated here: there is an absolute constant `C` such that for every finite
set `X` and every family `𝓕` with the property above (written `100 |F ∩ Y| ≥ |Y|`), some
subfamily of at most `C (⌊log₂ n⌋ + 1)` members covers `X`, where `n = |X|`.

Not stated here: the optimal order of `t`, which the question asks for and leaves open.
-/

namespace OMA.S_mo_467955

/-- The greedy bound `t = O(log n)`. -/
theorem main :
    ∃ C : ℕ, ∀ (X : Type) [Fintype X] [DecidableEq X] (𝓕 : Finset (Finset X)),
      (∀ Y : Finset X, ∃ F ∈ 𝓕, Y.card ≤ 100 * (F ∩ Y).card) →
        ∃ T ⊆ 𝓕, (∀ x : X, ∃ F ∈ T, x ∈ F) ∧
          T.card ≤ C * (Nat.log 2 (Fintype.card X) + 1) := by
  sorry

end OMA.S_mo_467955
