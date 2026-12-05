import Mathlib

namespace OMA.S_mo_433249

noncomputable def loopValue (a : ℂ) : ℂ := -(a ^ 2 + (a ^ 2)⁻¹)

-- The coefficients of the two crossing-free pairings are (x,y) inside
-- the disk and (u,v) outside. Gluing produces one loop or two.
noncomputable def closureBracket (d x y u v : ℂ) : ℂ :=
  x * (u * d ^ 2 + v * d) + y * (u * d + v * d ^ 2)

def oneDimensional (a : ℂ) : Prop :=
  let B := closureBracket (loopValue a)
  (∃ u v, B 1 0 u v ≠ 0) ∧
    ∃ c : ℂ, ∀ x y u v : ℂ, B x y u v = (x + c * y) * B 1 0 u v

theorem main : ∀ a : ℂ, a ≠ 0 →
    (oneDimensional a ↔ a ^ 12 = 1 ∧ a ^ 4 ≠ 1) := by
  sorry

end OMA.S_mo_433249
