import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace OMA.S_arxiv_2102_07529

-- An edge of an admissible XY cube surgeres circles of a single label.
-- The X circle count can be forgotten because it does not contribute to the cochain.
def surgery (isY isMerge : Bool) (before after : ℕ) : Prop :=
  if isY then
    if isMerge then before = after + 1 else after = before + 1
  else before = after

def signAdjustment (isY isMerge : Bool) : ZMod 2 :=
  if isY && isMerge then 1 else 0

/-- Sano, Lemma 3.7, on each square face of the admissible decorated cube.
The two arcs have labels a and b, fixed by their components, and occur in
opposite orders along the two boundary paths. The Y circle count is attached
to the vertex, so the two paths have the same starting and ending counts. -/
theorem main : ∀ (a b m₁ m₂ m₃ m₄ : Bool) (bottom left right top : ℕ),
    surgery a m₁ bottom left →
    surgery b m₂ left top →
    surgery b m₃ bottom right →
    surgery a m₄ right top →
    signAdjustment a m₁ + signAdjustment b m₂ +
      signAdjustment b m₃ + signAdjustment a m₄ = 0 := by
  sorry

end OMA.S_arxiv_2102_07529
