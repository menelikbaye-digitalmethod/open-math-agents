import Mathlib

/-!
# Ranks of a family of quadratic twists

Tito Piezas III, Questions 1 and 2, https://mathoverflow.net/questions/462632.

For the twists with prime d of the specified form, parity is predicted
by representation of d by x² + 72y². Rank two is predicted to require
representation by x² + 144y².
-/

namespace OMA.S_mo_462632

def twist (d : ℕ) : WeierstrassCurve.Affine ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0
    a₄ := 6 * (d : ℚ) ^ 2
    a₆ := -7 * (d : ℚ) ^ 3 }

noncomputable def mordellWeilRank (d : ℕ) : ℕ :=
  Module.finrank ℤ (twist d).Point

def RepresentedBy (d c : ℕ) : Prop :=
  ∃ x y : ℤ, (d : ℤ) = x ^ 2 + (c : ℤ) * y ^ 2

theorem main : ∀ d : ℕ, d.Prime → d % 6 = 1 → RepresentedBy d 3 →
    (Even (mordellWeilRank d) ↔ RepresentedBy d 72) ∧
    (mordellWeilRank d = 2 → RepresentedBy d 144) := by
  sorry

end OMA.S_mo_462632
