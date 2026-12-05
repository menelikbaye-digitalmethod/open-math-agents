import Mathlib

/-! # What does this number tell me about a convex lattice polygon?
https://mathoverflow.net/questions/187065 -/
namespace OMA.S_mo_187065

abbrev Plane := ℝ × ℝ

def lattice (z : ℤ × ℤ) : Plane := (z.1, z.2)

def IsLatticePolygon (P : Set Plane) : Prop :=
  (interior P).Nonempty ∧ ∃ A : Finset (ℤ × ℤ), P = convexHull ℝ (lattice '' (A : Set (ℤ × ℤ)))

noncomputable def i (P : Set Plane) : ℕ := (lattice ⁻¹' interior P).ncard
noncomputable def v (P : Set Plane) : ℕ := (lattice ⁻¹' frontier P).ncard
noncomputable def invariant (P : Set Plane) : ℤ :=
  (i P : ℤ)^2 + (3 + 2 * (v P : ℤ)) * (i P : ℤ) - 1

theorem main :
    (∀ P, IsLatticePolygon P →
      (invariant P = -1 ↔ i P = 0) ∧
      (i P : ℤ)^2 + 3 * (i P : ℤ) ≤ invariant P + 1) ∧
    (∀ N : ℕ, ∃ P, IsLatticePolygon P ∧ invariant P = -1 ∧
      N ≤ v P ∧ (N : ENNReal) ≤ MeasureTheory.volume P) := by sorry

end OMA.S_mo_187065
