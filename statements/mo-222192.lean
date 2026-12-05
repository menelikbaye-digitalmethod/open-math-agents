import Mathlib

/-!
# A strengthening of Chang's conjectures without GCH

Source: https://mathoverflow.net/questions/222192

This states Question 1. Given the usual transfer for two finite increasing lists of
infinite regular cardinals, one can require the elementary substructure realizing the
target cardinalities to contain the entire initial segment of order type `μ₀`. The
underlying set of the ambient structure is the initial ordinal of the largest source
cardinal. The transfer ranges over all countable first-order languages.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_222192

open FirstOrder

universe u

/-- The subset of the initial ordinal of `κ` consisting of ordinals below `α`. -/
def initialSegment (κ α : Cardinal.{u}) : Set κ.ord.ToType :=
  {x | (Ordinal.ToType.toOrd x : Ordinal) < α.ord}

/-- Chang transfer, optionally requiring all ordinals below the smallest target cardinal.
The structure can name the initial segments through unary predicates. -/
def ChangTransfer {n : ℕ} (κ μ : Fin (n + 1) → Cardinal.{u}) (containSmallest : Prop) : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] [L.Structure (κ (Fin.last n)).ord.ToType],
    ∃ B : L.ElementarySubstructure (κ (Fin.last n)).ord.ToType,
      (∀ i, Cardinal.mk {x : (κ (Fin.last n)).ord.ToType //
        x ∈ B ∧ x ∈ initialSegment (κ (Fin.last n)) (κ i)} = μ i) ∧
      (containSmallest → initialSegment (κ (Fin.last n)) (μ 0) ⊆ B)

theorem main :
    ∀ (n : ℕ) (κ μ : Fin (n + 1) → Cardinal.{u}),
      StrictMono κ → StrictMono μ → (∀ i, μ i ≤ κ i) →
      (∀ i, (κ i).IsRegular ∧ (μ i).IsRegular) →
      ChangTransfer κ μ False → ChangTransfer κ μ True := by
  sorry

end OMA.S_mo_222192
