import Mathlib

/-! # Stress tensors are not determined by beam forces and moments
Source: https://mathoverflow.net/questions/436283

On any measurable cross-section, the map taking a symmetric stress field to its
force and moment resultants is not injective. Here the beam axis is coordinate 0;
the other two coordinates describe the cross-section. The integrals are area
integrals, and the moment integrand is the cross product of (0,y,z) with the
traction. No constitutive or additional kinematic assumptions are imposed.
-/
namespace OMA.S_mo_436283
abbrev Stress := (ℝ × ℝ) → Matrix (Fin 3) (Fin 3) ℝ

def traction (s : Stress) (p : ℝ × ℝ) : Fin 3 → ℝ := fun i => s p i 0

def moment (s : Stress) (p : ℝ × ℝ) : Fin 3 → ℝ :=
  ![p.1 * traction s p 2 - p.2 * traction s p 1,
    p.2 * traction s p 0, -p.1 * traction s p 0]

noncomputable def forceResultant (D : Set (ℝ × ℝ)) (s : Stress) : Fin 3 → ℝ :=
  fun i => ∫ p in D, traction s p i

noncomputable def momentResultant (D : Set (ℝ × ℝ)) (s : Stress) : Fin 3 → ℝ :=
  fun i => ∫ p in D, moment s p i

theorem main : ∀ D : Set (ℝ × ℝ), MeasurableSet D →
    ∃ s t : Stress,
      (∀ p i j, s p i j = s p j i) ∧
      (∀ p i j, t p i j = t p j i) ∧
      (∀ p, s p ≠ t p) ∧
      forceResultant D s = forceResultant D t ∧
      momentResultant D s = momentResultant D t := by sorry
end OMA.S_mo_436283
