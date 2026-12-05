import Mathlib

/-! Source: Anders Vector, https://mathoverflow.net/questions/296521 (CC BY-SA).
The condition is equivalent to the existence of a largest ideal omitting a. -/

namespace OMA.S_mo_296521

theorem main : ∀ (R : Type*) [CommRing R] (a : R), a ≠ 0 →
    ((∀ b c : R, a = b + c → ∃ r : R, a = r * b ∨ a = r * c) ↔
      ∃ J : Ideal R, a ∉ J ∧ ∀ K : Ideal R, a ∉ K → K ≤ J) := by sorry

end OMA.S_mo_296521
