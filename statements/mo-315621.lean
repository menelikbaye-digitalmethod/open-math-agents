import Mathlib
/-! # Uniform boundedness of integral points for Mordell's equation
https://mathoverflow.net/questions/315621 -/
namespace OMA.S_mo_315621

/-- A proposed uniform bound, with both signs of each integral ordinate counted. -/
theorem main : ∃ B : ℕ, ∀ d : ℤ, d ≠ 0 → ∀ s : Finset (ℤ × ℤ),
    (∀ p ∈ s, p.2^2 = p.1^3 - d) → s.card ≤ B := by sorry
end OMA.S_mo_315621
