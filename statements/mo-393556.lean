import Mathlib

namespace OMA.S_mo_393556

/-- Source: https://mathoverflow.net/questions/393556
For the punctured closed disk, a surface of genus zero with one puncture and
one boundary circle, exp maps the closed left half-plane onto that disk and
is invariant under vertical translations by 2πi times an integer. This gives
the explicit map and deck-periodicity of the familiar covering; the local
covering property and simple connectedness are not formalized. -/
theorem main :
    (∀ w : ℂ, (∃ z : ℂ, z.re ≤ 0 ∧ Complex.exp z = w) ↔ w ≠ 0 ∧ ‖w‖ ≤ 1) ∧
    (∀ (z : ℂ) (n : ℤ), Complex.exp (z + n * (2 * Real.pi * Complex.I)) = Complex.exp z) := by
  sorry

end OMA.S_mo_393556