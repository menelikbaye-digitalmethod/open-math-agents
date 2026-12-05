import FormalConjectures.Mathoverflow.«34145»

/-! Reduction of the infinite rectangle packing to finite geometric packings and the
compactness transfer from every finite initial segment to an infinite configuration. -/

namespace OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R1

open Mathoverflow34145

/-- Every finite initial segment of the rectangles can be packed inside the unit square. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ c : Configuration,
    (∀ n : ℕ, n < N → (c.rect n).toSet ⊆ unitSquare) ∧
    ∀ m n : ℕ, m < N → n < N → m ≠ n →
      interior (c.rect m).toSet ∩ interior (c.rect n).toSet = ∅

/-- Compactness transfer: finite initial-segment packings converge, after selection, to a
packing of the whole sequence inside the unit square. -/
def H2 : Prop :=
  (∀ N : ℕ, ∃ c : Configuration,
    (∀ n : ℕ, n < N → (c.rect n).toSet ⊆ unitSquare) ∧
    ∀ m n : ℕ, m < N → n < N → m ≠ n →
      interior (c.rect m).toSet ∩ interior (c.rect n).toSet = ∅) →
  ∃ c : Configuration, (∀ n, (c.rect n).toSet ⊆ unitSquare) ∧ c.IsPacking

theorem main : H1 → H2 → type_of% @Mathoverflow34145.rectangles_pack_unit_square := by
  intro hfinite hcompact
  exact hcompact hfinite

end OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R1
