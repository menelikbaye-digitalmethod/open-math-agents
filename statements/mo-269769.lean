import Mathlib

/-!
# The weakest condition guarantees some Separation-type of convex sets in Banach spaces
Source: https://mathoverflow.net/questions/269769

For two nonempty convex sets, zero outside the closure of their difference is
necessary and sufficient for a uniform positive-gap separation by a continuous
functional. No interiority or compactness hypothesis is imposed.
-/
namespace OMA.S_mo_269769
open scoped Pointwise

theorem main : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A B : Set E), Convex ℝ A → Convex ℝ B → A.Nonempty → B.Nonempty →
    ((0 : E) ∉ closure (A - B) ↔
      ∃ (f : E →L[ℝ] ℝ) (c ε : ℝ), f ≠ 0 ∧ 0 < ε ∧
        (∀ a ∈ A, f a ≤ c) ∧ (∀ b ∈ B, c + ε ≤ f b)) := by
  sorry

end OMA.S_mo_269769
