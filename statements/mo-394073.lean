import Mathlib

namespace OMA.S_mo_394073

open MeasureTheory
open scoped Matrix

abbrev Point := Fin 3 → ℝ
abbrev Displacement := Point → Point

/-- The enclosed volume under the displacement, computed on the enclosed region. -/
noncomputable def deformedVolume (Ω : Set Point) (u : Displacement) : ℝ :=
  volume.real ((fun x ↦ x + u x) '' Ω)

noncomputable def constantPressure (Ω : Set Point) (p : ℝ) (u : Displacement) : ℝ :=
  -p * deformedVolume Ω u

noncomputable def inverseVolumePressure (Ω : Set Point) (C : ℝ) (u : Displacement) : ℝ :=
  -C * Real.log (deformedVolume Ω u)

/-- An ambient smooth deformation acts on a closed reference surface by restriction. -/
def SmoothDeformation (u : Displacement) : Prop :=
  ∃ e : Point ≃ₜ Point, (∀ x, e x = x + u x) ∧
    ContDiff ℝ ⊤ e ∧ ContDiff ℝ ⊤ e.symm

def matrixDisplacement (A : Matrix (Fin 3) (Fin 3) ℝ) : Displacement :=
  fun x ↦ A *ᵥ x - x

def positiveColumn (A : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) : Set Point :=
  {v | 0 < (A.updateCol j v).det}

/-- Both pressure potentials can fail midpoint convexity arbitrarily close to the
identity, even for smooth ambient deformations. Both are convex when varying one
column of an orientation-preserving linear deformation. -/
theorem main : ∀ (Ω : Set Point), 0 < volume.real Ω →
    ∀ (p C : ℝ), 0 < p → 0 < C →
      (∃ w : Point →ₗ[ℝ] Point, ∀ t : ℝ, 0 < t →
        SmoothDeformation (fun x ↦ t • w x) ∧
        SmoothDeformation (fun x ↦ (-t) • w x) ∧
        SmoothDeformation 0 ∧
        0 < deformedVolume Ω (fun x ↦ t • w x) ∧
        0 < deformedVolume Ω (fun x ↦ (-t) • w x) ∧
        (constantPressure Ω p (fun x ↦ t • w x) +
          constantPressure Ω p (fun x ↦ (-t) • w x)) / 2 <
            constantPressure Ω p 0 ∧
        (inverseVolumePressure Ω C (fun x ↦ t • w x) +
          inverseVolumePressure Ω C (fun x ↦ (-t) • w x)) / 2 <
            inverseVolumePressure Ω C 0) ∧
      (∀ (A : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3),
        (∀ v ∈ positiveColumn A j, SmoothDeformation (matrixDisplacement (A.updateCol j v))) ∧
        ConvexOn ℝ (positiveColumn A j)
          (fun v ↦ constantPressure Ω p (matrixDisplacement (A.updateCol j v))) ∧
        ConvexOn ℝ (positiveColumn A j)
          (fun v ↦ inverseVolumePressure Ω C (matrixDisplacement (A.updateCol j v)))) := by
  sorry

end OMA.S_mo_394073
