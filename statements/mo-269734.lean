import Mathlib

/-! # Is algebraic geometry related to conical intersection in potential energy surface of molecules?
Source: https://mathoverflow.net/questions/269734
-/
namespace OMA.S_mo_269734

abbrev Plane := ℝ × ℝ
noncomputable def radius (u : Plane) := Real.sqrt (u.1 ^ 2 + u.2 ^ 2)
def splitting (a b c : Plane → ℝ) (r : Plane) : Plane := (a r - c r, 2 * b r)
noncomputable def upper (a b c : Plane → ℝ) (r : Plane) := (a r + c r + radius (splitting a b c r)) / 2
noncomputable def lower (a b c : Plane → ℝ) (r : Plane) := (a r + c r - radius (splitting a b c r)) / 2

open Filter Topology in
/-- The two-state spectral equation, its algebraic degeneracy locus, and the
linear opening of the gap at a transverse degeneracy. -/
theorem main : ∀ a b c : Plane → ℝ,
    (∀ r, (∀ E : ℝ, (!![a r, b r; b r, c r]).charpoly.eval E = 0 ↔ E = upper a b c r ∨ E = lower a b c r) ∧
      (upper a b c r - lower a b c r)^2 = (a r - c r)^2 + 4 * (b r)^2 ∧
      (upper a b c r = lower a b c r ↔ a r = c r ∧ b r = 0)) ∧
    (∀ (p : Plane) (D : Plane ≃L[ℝ] Plane), splitting a b c p = 0 → HasFDerivAt (splitting a b c) (D : Plane →L[ℝ] Plane) p → ∀ v : Plane, v ≠ 0 →
      0 < radius (D v) ∧ Tendsto (fun t : ℝ => (upper a b c (p + t • v) - lower a b c (p + t • v)) / |t|) (𝓝[≠] 0) (𝓝 (radius (D v)))) := by sorry

end OMA.S_mo_269734
