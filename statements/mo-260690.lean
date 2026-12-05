import Mathlib

/-!
# Cancellation of primitive sets in the restricted power monoid of `ℕ`

Source: https://mathoverflow.net/questions/260690

Question (MathOverflow 260690, 2017). Let `𝒫_{fin,0}(ℕ)` be the monoid of finite subsets of `ℕ`
containing `0` under set addition `X + Y = {x + y : x ∈ X, y ∈ Y}`. A set `X ∈ 𝒫_{fin,0}(ℕ)` with
`X ≠ {0}` is *primitive* (an atom) if there are no `A, B ∈ 𝒫_{fin,0}(ℕ)` with `|A|, |B| ≥ 2` and
`X = A + B`. Is it true that for every primitive `A` there exist primitive `B, C` with `B ≠ C`
but `A + B = A + C` (resp., with `A ≠ B` and `A + C = B + C`)?

`main` answers both questions: the first is true, and the second is false.

Conventions:
* Elements of `𝒫_{fin,0}(ℕ)` are `Finset ℕ` containing `0`; `X + Y` is the pointwise sum.
* `IsPrimitive X` says `0 ∈ X`, `X ≠ {0}` and `X` is not a sum `Y + Z` of two sets containing
  `0` with at least two elements each.
-/

namespace OMA.S_mo_260690

open Pointwise

/-- `X` is a primitive set (an atom of the restricted power monoid `𝒫_{fin,0}(ℕ)`). -/
def IsPrimitive (X : Finset ℕ) : Prop :=
  0 ∈ X ∧ X ≠ {0} ∧
    ¬ ∃ Y Z : Finset ℕ, 0 ∈ Y ∧ 0 ∈ Z ∧ 2 ≤ Y.card ∧ 2 ≤ Z.card ∧ X = Y + Z

/-- For every primitive `A` there are primitive `B ≠ C` with `A + B = A + C`, but it is not
true that for every primitive `A` there are primitive `B, C` with `A ≠ B` and `A + C = B + C`. -/
theorem main :
    (∀ A : Finset ℕ, IsPrimitive A →
        ∃ B C : Finset ℕ, IsPrimitive B ∧ IsPrimitive C ∧ B ≠ C ∧ A + B = A + C) ∧
      ¬ (∀ A : Finset ℕ, IsPrimitive A →
        ∃ B C : Finset ℕ, IsPrimitive B ∧ IsPrimitive C ∧ A ≠ B ∧ A + C = B + C) := by
  sorry

end OMA.S_mo_260690
